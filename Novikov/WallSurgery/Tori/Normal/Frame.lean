module

public import Novikov.WallSurgery.Tori.Normal.Collar
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Real
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (StableFraming appendStab)

variable {K k n : ℕ} {γ : Twist k K} {y y' : StructureRep k n} {e : TwistedEmbedding K γ y}
  {e' : TwistedEmbedding K γ y'} {H : ContinuousMap.Homotopy e.collapse e'.collapse}

abbrev LevelFrameSpace (K k n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin (k + 1)) × Fibre K

def angleCoords (p : LevelAmbient K k n) : LevelAmbient K k n →ₗ[ℝ] LevelFrameSpace K k n where
  toFun v := (WithLp.toLp 2 fun i => (v.1 i / p.1 i).im / (2 * π), v.2.1, v.2.2)
  map_add' v w := Prod.ext (PiLp.ext fun i => by
    change ((v.1 i + w.1 i) / p.1 i).im / (2 * π) =
      (v.1 i / p.1 i).im / (2 * π) + (w.1 i / p.1 i).im / (2 * π)
    rw [add_div, Complex.add_im, add_div]) rfl
  map_smul' c v := Prod.ext (PiLp.ext fun i => by
    change ((c • v.1 i) / p.1 i).im / (2 * π) = c * ((v.1 i / p.1 i).im / (2 * π))
    rw [Complex.real_smul, mul_div_assoc, Complex.im_ofReal_mul, mul_div_assoc]) rfl

def angleLift (p : LevelAmbient K k n) : LevelFrameSpace K k n →L[ℝ] LevelAmbient K k n :=
  (ContinuousLinearMap.pi fun i => ((EuclideanSpace.proj i).comp
    (ContinuousLinearMap.fst ℝ _ _)).smulRight (2 * π * (Complex.I * p.1 i))).prod
    (ContinuousLinearMap.snd ℝ _ _)

theorem sub_angleLift_angleCoords {p : LevelAmbient K k n} (h : ∀ i, p.1 i ≠ 0)
    (v : LevelAmbient K k n) :
    v - angleLift p (angleCoords p v) = (fun i => (v.1 i / p.1 i).re • p.1 i, 0, 0) := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (sub_self _) (sub_self _))
  change v.1 i - ((v.1 i / p.1 i).im / (2 * π)) • (2 * π * (Complex.I * p.1 i)) =
    (v.1 i / p.1 i).re • p.1 i
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
  have e₁ : v.1 i = (v.1 i / p.1 i) * p.1 i := (div_mul_cancel₀ _ (h i)).symm
  set q := v.1 i / p.1 i with hq
  rw [e₁, Complex.real_smul, Complex.real_smul]
  conv_lhs => arg 1; arg 1; rw [← Complex.re_add_im q]
  push_cast
  field_simp
  ring

section RightInverse

variable {E₁ E₂ E₃ F : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₃]
  [InnerProductSpace ℝ E₃] [CompleteSpace E₃] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

def transposeProd (C : E₁ × E₂ × E₃ →L[ℝ] F) : F →L[ℝ] E₁ × E₂ × E₃ :=
  (ContinuousLinearMap.adjoint (C.comp (ContinuousLinearMap.inl ℝ E₁ (E₂ × E₃)))).prod
    ((ContinuousLinearMap.adjoint (C.comp ((ContinuousLinearMap.inr ℝ E₁ (E₂ × E₃)).comp
      (ContinuousLinearMap.inl ℝ E₂ E₃)))).prod
      (ContinuousLinearMap.adjoint (C.comp ((ContinuousLinearMap.inr ℝ E₁ (E₂ × E₃)).comp
        (ContinuousLinearMap.inr ℝ E₂ E₃)))))

theorem inner_apply_eq (C : E₁ × E₂ × E₃ →L[ℝ] F) (w : F) (t : E₁ × E₂ × E₃) :
    inner ℝ w (C t) = inner ℝ (transposeProd C w).1 t.1 +
      inner ℝ (transposeProd C w).2.1 t.2.1 + inner ℝ (transposeProd C w).2.2 t.2.2 := by
  have h : C t = C (t.1, 0, 0) + C (0, t.2.1, 0) + C (0, 0, t.2.2) := by
    rw [← map_add, ← map_add]
    congr 1
    simp
  rw [h, inner_add_right, inner_add_right]
  change _ = inner ℝ (ContinuousLinearMap.adjoint _ w) t.1 +
    inner ℝ (ContinuousLinearMap.adjoint _ w) t.2.1 +
      inner ℝ (ContinuousLinearMap.adjoint _ w) t.2.2
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left]
  rfl

variable [FiniteDimensional ℝ F]

theorem isUnit_comp_transposeProd {C : E₁ × E₂ × E₃ →L[ℝ] F} (hC : Surjective C) :
    IsUnit (C.comp (transposeProd C)) := by
  have hi : Injective (C.comp (transposeProd C)) := by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    have h := inner_apply_eq C w (transposeProd C w)
    change C (transposeProd C w) = 0 at hw
    rw [hw, inner_zero_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at h
    have h₁ := sq_nonneg ‖(transposeProd C w).1‖
    have h₂ := sq_nonneg ‖(transposeProd C w).2.1‖
    have h₃ := sq_nonneg ‖(transposeProd C w).2.2‖
    have z : transposeProd C w = 0 := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
      · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
      · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    obtain ⟨t, ht⟩ := hC w
    have h' := inner_apply_eq C w t
    rw [z, ht] at h'
    simp only [Prod.fst_zero, Prod.snd_zero, inner_zero_left, add_zero] at h'
    exact inner_self_eq_zero.1 h'
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hi, ?_⟩
  exact (LinearMap.injective_iff_surjective (f := (C.comp (transposeProd C)).toLinearMap)).1 hi

def rightInverseProd (C : E₁ × E₂ × E₃ →L[ℝ] F) : F →L[ℝ] E₁ × E₂ × E₃ :=
  (transposeProd C).comp (Ring.inverse (C.comp (transposeProd C)))

theorem apply_rightInverseProd {C : E₁ × E₂ × E₃ →L[ℝ] F} (hC : Surjective C) (w : F) :
    C (rightInverseProd C w) = w := by
  obtain ⟨c, hc⟩ := isUnit_comp_transposeProd hC
  change (C.comp (transposeProd C) * Ring.inverse (C.comp (transposeProd C))) w = w
  rw [← hc, Ring.inverse_unit, Units.mul_inv]
  rfl

theorem rightInverseProd_eq {C : E₁ × E₂ × E₃ →L[ℝ] F} (hC : Surjective C) {w z : F}
    {t : E₁ × E₂ × E₃} (ht : C t = w) (hz : transposeProd C z = t) :
    rightInverseProd C w = t := by
  obtain ⟨c, hc⟩ := isUnit_comp_transposeProd hC
  have h : (C.comp (transposeProd C)) z = w := by
    change C (transposeProd C z) = w
    rw [hz, ht]
  have h' : Ring.inverse (C.comp (transposeProd C)) w = z := by
    rw [← h, ← hc, Ring.inverse_unit]
    change ((c⁻¹ : (F →L[ℝ] F)ˣ) * (c : F →L[ℝ] F) : F →L[ℝ] F) z = z
    rw [Units.inv_mul]
    rfl
  change transposeProd C (Ring.inverse (C.comp (transposeProd C)) w) = t
  rw [h', hz]

theorem continuousAt_rightInverseProd {X : Type*} [TopologicalSpace X]
    {C : X → E₁ × E₂ × E₃ →L[ℝ] F} {x : X} (hC : ContinuousAt C x) (hs : Surjective (C x)) :
    ContinuousAt (fun x => rightInverseProd (C x)) x := by
  have ht : ContinuousAt (fun x => transposeProd (C x)) x := by
    have h : Continuous (transposeProd : (E₁ × E₂ × E₃ →L[ℝ] F) → F →L[ℝ] E₁ × E₂ × E₃) := by
      refine continuous_clm_apply.2 fun w => ?_
      refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
      all_goals
        exact (ContinuousLinearMap.adjoint.continuous.comp
          (continuous_id.clm_comp continuous_const)).clm_apply continuous_const
    exact h.continuousAt.comp hC
  obtain ⟨c, hc⟩ := isUnit_comp_transposeProd hs
  have hi : ContinuousAt (fun x => Ring.inverse ((C x).comp (transposeProd (C x)))) x := by
    have h : ContinuousAt Ring.inverse ((C x).comp (transposeProd (C x))) :=
      hc ▸ NormedRing.inverse_continuousAt c
    exact h.comp (f := fun x => (C x).comp (transposeProd (C x))) (hC.clm_comp ht)
  exact ht.clm_comp hi

end RightInverse

namespace LevelFunction

variable (Φ : LevelFunction H)

def pointDeriv (x : Φ.Total) : (Fin (k + n + 1) → ℝ) →L[ℝ] LevelAmbient K k n :=
  mfderiv (manifoldModel (k + n + 1)) 𝓘(ℝ, LevelAmbient K k n) Φ.point x

theorem mfderiv_comp_point {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : LevelAmbient K k n → G) {x : Φ.Total} (hg : DifferentiableAt ℝ g (Φ.point x))
    (v : Fin (k + n + 1) → ℝ) :
    mfderiv (manifoldModel (k + n + 1)) 𝓘(ℝ, G) (g ∘ Φ.point) x v =
      fderiv ℝ g (Φ.point x) (Φ.pointDeriv x v) := by
  have h := mfderiv_comp (I' := 𝓘(ℝ, LevelAmbient K k n)) x hg.mdifferentiableAt
    ((Φ.contMDiff_point x).mdifferentiableAt (by simp))
  rw [h, mfderiv_eq_fderiv]
  rfl

theorem fderiv_pointDeriv_of_const {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : LevelAmbient K k n → G) {x : Φ.Total} (hg : DifferentiableAt ℝ g (Φ.point x)) (c : G)
    (hc : ∀ z, g (Φ.point z) = c) (v : Fin (k + n + 1) → ℝ) :
    fderiv ℝ g (Φ.point x) (Φ.pointDeriv x v) = 0 := by
  rw [← Φ.mfderiv_comp_point g hg, show g ∘ Φ.point = fun _ => c from funext hc, mfderiv_const]
  rfl

theorem injective_pointDeriv (x : Φ.Total) : Injective (Φ.pointDeriv x) := by
  have h := mfderiv_comp (I' := 𝓘(ℝ, Fin (levelRank K k n) → ℝ)) x
    (((levelCoords K k n).contDiff.contMDiff (n := ∞) _).mdifferentiableAt (by simp))
    ((Φ.levelSet.contMDiff_val x).mdifferentiableAt (by simp))
  intro a b hab
  refine Φ.levelSet.injective_mfderiv_val x ((levelCoords K k n).injective ?_)
  have h₂ : mfderiv 𝓘(ℝ, Fin (levelRank K k n) → ℝ) 𝓘(ℝ, LevelAmbient K k n) (levelCoords K k n)
      x.1 = (levelCoords K k n : (Fin (levelRank K k n) → ℝ) →L[ℝ] LevelAmbient K k n) := by
    rw [mfderiv_eq_fderiv]
    exact (levelCoords K k n).fderiv
  have h₃ : ∀ v, Φ.pointDeriv x v = levelCoords K k n
      (mfderiv (manifoldModel (k + n + 1)) 𝓘(ℝ, Fin (levelRank K k n) → ℝ)
        (Subtype.val : Φ.Total → _) x v) := fun v =>
    (DFunLike.congr_fun h v).trans (DFunLike.congr_fun h₂ _)
  rw [h₃, h₃] at hab
  exact hab

theorem re_pointDeriv (x : Φ.Total) (v : Fin (k + n + 1) → ℝ) (i : Fin n) :
    ((Φ.pointDeriv x v).1 i / (Φ.point x).1 i).re = 0 := by
  have hd : HasFDerivAt (fun p : LevelAmbient K k n => ‖p.1 i‖ ^ 2)
      ((2 • innerSL ℝ ((Φ.point x).1 i)).comp ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ _ _))) (Φ.point x) :=
    (((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _) :
      LevelAmbient K k n →L[ℝ] ℂ).hasFDerivAt.norm_sq)
  have h := Φ.fderiv_pointDeriv_of_const _ hd.differentiableAt 1
    (fun z => by rw [Φ.norm_circle, one_pow]) v
  rw [hd.fderiv] at h
  change 2 • inner ℝ ((Φ.point x).1 i) ((Φ.pointDeriv x v).1 i) = 0 at h
  have h₁ : ‖(Φ.point x).1 i‖ = 1 := Φ.norm_circle x i
  have h₂ : Complex.normSq ((Φ.point x).1 i) = 1 := by
    rw [Complex.normSq_eq_norm_sq, h₁, one_pow]
  rw [two_nsmul, Complex.inner] at h
  rw [Complex.div_re, h₂, div_one, div_one]
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h
  linarith

def constraint (x : Φ.Total) : LevelFrameSpace K k n →L[ℝ] Fibre K :=
  (fderiv ℝ Φ.toFun (Φ.point x)).comp (angleLift (Φ.point x))

theorem surjective_constraint (x : Φ.Total) : Surjective (Φ.constraint x) := by
  intro d
  obtain ⟨v, hv⟩ := Φ.surjective _ (Φ.point_mem x) (Φ.toFun_point x) d
  refine ⟨angleCoords (Φ.point x) v, ?_⟩
  have h := congrArg (fderiv ℝ Φ.toFun (Φ.point x))
    (sub_angleLift_angleCoords (Φ.circle_ne_zero x) v)
  rw [map_sub, hv, Φ.fderiv_radial_circle (Φ.point_mem x)] at h
  exact (sub_eq_zero.1 h).symm

def normalLift (x : Φ.Total) : Fibre K →L[ℝ] LevelFrameSpace K k n :=
  rightInverseProd (Φ.constraint x)

theorem continuous_fderiv_point : Continuous fun x : Φ.Total => fderiv ℝ Φ.toFun (Φ.point x) :=
  ((Φ.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_levelDom H)
    (mod_cast le_top)).comp_continuous Φ.continuous_point Φ.point_mem)

theorem continuous_constraint : Continuous Φ.constraint := by
  refine Φ.continuous_fderiv_point.clm_comp ?_
  have h : Continuous (angleLift : LevelAmbient K k n → LevelFrameSpace K k n →L[ℝ] _) := by
    refine continuous_clm_apply.2 fun τ => ?_
    change Continuous fun p : LevelAmbient K k n =>
      ((fun i => τ.1 i • (2 * π * (Complex.I * p.1 i))), τ.2)
    refine (continuous_pi fun i => ?_).prodMk continuous_const
    exact (continuous_const.mul (continuous_const.mul
      ((continuous_apply i).comp continuous_fst))).const_smul (τ.1 i)
  exact h.comp Φ.continuous_point

theorem continuous_normalLift : Continuous Φ.normalLift :=
  continuous_iff_continuousAt.2 fun x =>
    continuousAt_rightInverseProd Φ.continuous_constraint.continuousAt (Φ.surjective_constraint x)

def frameVector (x : Φ.Total) (v : Fin (k + n + 1) → ℝ) (w : Fin K → ℝ) : LevelFrameSpace K k n :=
  angleCoords (Φ.point x) (Φ.pointDeriv x v) + Φ.normalLift x (WithLp.toLp 2 w)

def frameCoords (K k n : ℕ) : LevelFrameSpace K k n →L[ℝ] (Fin (k + n + 1) → ℝ) × (Fin K → ℝ) :=
  let b : LevelFrameSpace K k n →L[ℝ] Fin (k + 1) → ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (k + 1) => ℝ).toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let θ : LevelFrameSpace K k n →L[ℝ] Fin n → ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ _ _)
  let w : LevelFrameSpace K k n →L[ℝ] Fin K → ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin K => ℝ).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  (((LinearEquiv.funCongrLeft ℝ ℝ (finCongr (by omega : k + n + 1 = k + 1 + n))).toContinuousLinearEquiv
    : (Fin (k + 1 + n) → ℝ) ≃L[ℝ] (Fin (k + n + 1) → ℝ)).toContinuousLinearMap.comp
      ((appendStab (k + 1) n).toContinuousLinearMap.comp (b.prod θ))).prod w

theorem injective_frameCoords : Injective (frameCoords K k n) := by
  intro a b h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  have h₃ := (appendStab (k + 1) n).injective
    ((LinearEquiv.funCongrLeft ℝ ℝ
      (finCongr (by omega : k + n + 1 = k + 1 + n))).injective h₁)
  obtain ⟨h₄, h₅⟩ := Prod.ext_iff.1 h₃
  exact Prod.ext (WithLp.ofLp_injective 2 h₅) (Prod.ext (WithLp.ofLp_injective 2 h₄)
    (WithLp.ofLp_injective 2 h₂))

def frameMap (x : Φ.Total) :
    ((Fin (k + n + 1) → ℝ) × (Fin K → ℝ) × (Fin 0 → ℝ)) →L[ℝ]
      (Fin (k + n + 1) → ℝ) × (Fin K → ℝ) × (Fin 0 → ℝ) :=
  let τ : ((Fin (k + n + 1) → ℝ) × (Fin K → ℝ) × (Fin 0 → ℝ)) →L[ℝ] LevelFrameSpace K k n :=
    (LinearMap.toContinuousLinearMap ((angleCoords (Φ.point x)).comp
      (Φ.pointDeriv x).toLinearMap)).comp (ContinuousLinearMap.fst ℝ _ _) +
    (Φ.normalLift x).comp
      ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin K => ℝ).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  (((ContinuousLinearMap.fst ℝ _ _).comp ((frameCoords K k n).comp τ)).prod
    (((ContinuousLinearMap.snd ℝ _ _).comp ((frameCoords K k n).comp τ)).prod
      ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

theorem frameMap_apply (x : Φ.Total) (v : Fin (k + n + 1) → ℝ) (w : Fin K → ℝ) (u : Fin 0 → ℝ) :
    Φ.frameMap x (v, w, u) = ((frameCoords K k n (Φ.frameVector x v w)).1,
      (frameCoords K k n (Φ.frameVector x v w)).2, u) := rfl

theorem injective_frameMap (x : Φ.Total) : Injective (Φ.frameMap x) := by
  refine (injective_iff_map_eq_zero _).2 fun ⟨v, w, u⟩ h => ?_
  rw [frameMap_apply] at h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
  have hτ : Φ.frameVector x v w = 0 := injective_frameCoords (by
    rw [map_zero]
    exact Prod.ext h₁ h₂)
  have h₄ : Φ.constraint x (angleCoords (Φ.point x) (Φ.pointDeriv x v)) = 0 := by
    have e : angleLift (Φ.point x) (angleCoords (Φ.point x) (Φ.pointDeriv x v)) =
        Φ.pointDeriv x v := by
      have h := sub_angleLift_angleCoords (Φ.circle_ne_zero x) (Φ.pointDeriv x v)
      have z : (fun i => ((Φ.pointDeriv x v).1 i / (Φ.point x).1 i).re • (Φ.point x).1 i) = 0 :=
        funext fun i => by rw [Φ.re_pointDeriv, zero_smul]; rfl
      rw [z] at h
      exact (sub_eq_zero.1 h).symm
    change fderiv ℝ Φ.toFun (Φ.point x) (angleLift (Φ.point x) _) = 0
    rw [e]
    exact Φ.fderiv_pointDeriv_of_const Φ.toFun (Φ.differentiableAt (Φ.point_mem x)) 0
      Φ.toFun_point v
  have hw : WithLp.toLp 2 w = 0 := by
    have h := congrArg (Φ.constraint x) hτ
    rw [frameVector, map_add, h₄, zero_add, map_zero] at h
    rwa [normalLift, apply_rightInverseProd (Φ.surjective_constraint x)] at h
  have hA : angleCoords (Φ.point x) (Φ.pointDeriv x v) = 0 := by
    rw [frameVector, hw, map_zero, add_zero] at hτ
    exact hτ
  have hv : Φ.pointDeriv x v = 0 := by
    have h := sub_angleLift_angleCoords (Φ.circle_ne_zero x) (Φ.pointDeriv x v)
    have z : (fun i => ((Φ.pointDeriv x v).1 i / (Φ.point x).1 i).re • (Φ.point x).1 i) = 0 :=
      funext fun i => by rw [Φ.re_pointDeriv, zero_smul]; rfl
    rw [z, hA, map_zero, sub_zero] at h
    exact h
  have hv0 : v = 0 := Φ.injective_pointDeriv x (hv.trans (map_zero _).symm)
  have hw0 : w = 0 := by
    have h := congrArg WithLp.ofLp hw
    simpa using h
  exact Prod.ext hv0 (Prod.ext hw0 h₃)

theorem continuous_frameMap :
    Continuous fun p : TangentBundle (manifoldModel (k + n + 1)) Φ.Total × (Fin K → ℝ) ×
      (Fin 0 → ℝ) => Φ.frameMap p.1.proj (p.1.2, p.2) := by
  have hb : Continuous fun p : TangentBundle (manifoldModel (k + n + 1)) Φ.Total × (Fin K → ℝ) ×
      (Fin 0 → ℝ) => p.1.proj :=
    (FiberBundle.continuous_proj (Fin (k + n + 1) → ℝ)
      (TangentSpace (manifoldModel (k + n + 1)) : Φ.Total → Type)).comp continuous_fst
  have hd : Continuous fun p : TangentBundle (manifoldModel (k + n + 1)) Φ.Total × (Fin K → ℝ) ×
      (Fin 0 → ℝ) => Φ.pointDeriv p.1.proj p.1.2 := by
    have h := Φ.contMDiff_point.continuous_tangentMap (by simp)
    exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, LevelAmbient K k n)).continuous.comp (h.comp continuous_fst))
  have hp := Φ.continuous_point.comp hb
  have hA : Continuous fun p : TangentBundle (manifoldModel (k + n + 1)) Φ.Total × (Fin K → ℝ) ×
      (Fin 0 → ℝ) => angleCoords (Φ.point p.1.proj) (Φ.pointDeriv p.1.proj p.1.2) := by
    refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).prodMk
      ((continuous_fst.comp (continuous_snd.comp hd)).prodMk
        (continuous_snd.comp (continuous_snd.comp hd)))
    exact (Complex.continuous_im.comp (((continuous_apply i).comp (continuous_fst.comp hd)).div
      ((continuous_apply i).comp (continuous_fst.comp hp))
      fun p => Φ.circle_ne_zero _ i)).div_const _
  have hτ : Continuous fun p : TangentBundle (manifoldModel (k + n + 1)) Φ.Total × (Fin K → ℝ) ×
      (Fin 0 → ℝ) => Φ.frameVector p.1.proj p.1.2 p.2.1 :=
    hA.add ((Φ.continuous_normalLift.comp hb).clm_apply
      ((PiLp.continuous_toLp 2 _).comp (continuous_fst.comp continuous_snd)))
  exact (continuous_fst.comp ((frameCoords K k n).continuous.comp hτ)).prodMk
    ((continuous_snd.comp ((frameCoords K k n).continuous.comp hτ)).prodMk
      (continuous_snd.comp continuous_snd))

theorem bijective_frameMap (x : Φ.Total) : Bijective (Φ.frameMap x) :=
  ⟨Φ.injective_frameMap x, (LinearMap.injective_iff_surjective
    (f := (Φ.frameMap x).toLinearMap)).1 (Φ.injective_frameMap x)⟩

theorem normalLift_collarMap (a : collarDomain (k + 1) n (equatorBand k))
    (ha : (a.1.2.2 : ℝ) ≤ 1 / 2) (w : Fibre K) :
    Φ.normalLift (Φ.collarMap a) w =
      (0, 0, twistOp γ (initCoords ((collarPoint a.1 : Target (k + 1) n).1 :
        EuclideanSpace ℝ (Fin (k + 1)))) w) := by
  set x := Φ.collarMap a with hx
  set p := Φ.point x with hp
  have hp' : p = collarSource a := Φ.point_collarMap a
  have hr : 3 / 4 ≤ ‖p.2.1‖ := by
    rw [hp', norm_collarSource]
    linarith
  have hz : |p.2.1 (Fin.last k)| < sin (π / 8) * ‖p.2.1‖ := by
    have h₀ : 0 < 1 - (a.1.2.2 : ℝ) / 2 := lt_trans (by norm_num) (collarRadius a).1
    rw [hp', norm_collarSource]
    change |(1 - (a.1.2.2 : ℝ) / 2) * (a.1.1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)| < _
    rw [abs_mul, abs_of_pos h₀, mul_comm (sin (π / 8))]
    exact mul_lt_mul_of_pos_left a.2.1 h₀
  have hib := (levelValue_band H p (le_trans (by norm_num) hr) hz).1
  set T := twistOp γ (initCoords p.2.1) with hT
  have hbc : Continuous fun q : LevelAmbient K k n => q.2.1 := continuous_fst.comp continuous_snd
  have heq : Φ.toFun =ᶠ[𝓝 p]
      fun q => Ring.inverse (twistOp γ (initCoords q.2.1)) q.2.2 := by
    have h₁ : ∀ᶠ q in 𝓝 p, q ∈ levelDom H :=
      (isOpen_levelDom H).mem_nhds (Φ.point_mem x)
    have h₂ : ∀ᶠ q in 𝓝 p, 1 / 2 < ‖q.2.1‖ :=
      hbc.norm.continuousAt.eventually_const_lt (lt_of_lt_of_le (by norm_num) hr)
    have h₃ : ∀ᶠ q in 𝓝 p, |q.2.1 (Fin.last k)| < sin (π / 8) * ‖q.2.1‖ :=
      ((PiLp.continuous_apply 2 _ (Fin.last k)).comp hbc).abs.continuousAt.eventually_lt
        (continuous_const.mul hbc.norm).continuousAt hz
    filter_upwards [h₁, h₂, h₃] with q q₁ q₂ q₃
    rw [Φ.eq_of_le q q₁ q₂.le]
    exact levelFun_of_eq H (levelValue_band H q (le_trans (by norm_num) q₂.le) q₃).2
  have hw : p.2.2 = 0 := by
    rw [hp']
    rfl
  have hd : fderiv ℝ Φ.toFun p = (Ring.inverse T).comp
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (k + 1))) (Fibre K)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℂ) _)) := by
    rw [heq.fderiv_eq]
    have htw : DifferentiableAt ℝ (fun q : LevelAmbient K k n =>
        Ring.inverse (twistOp γ (initCoords q.2.1))) p := by
      have h₁ : DifferentiableAt ℝ (twistOp γ) (initCoords p.2.1) :=
        (e.contDiffOn_twistOp.contDiffAt (isOpen_ne.mem_nhds hib)).differentiableAt (by simp)
      have h₂ : DifferentiableAt ℝ (fun q : LevelAmbient K k n => initCoords q.2.1) p :=
        initCoords.differentiableAt.comp p (differentiableAt_fst.comp p differentiableAt_snd)
      obtain ⟨c, hc⟩ := isUnit_twistOp γ (initCoords p.2.1)
      have h₃ : DifferentiableAt ℝ Ring.inverse (twistOp γ (initCoords p.2.1)) :=
        hc ▸ differentiableAt_inverse c.isUnit
      exact h₃.comp p (h₁.comp p h₂)
    have h := htw.hasFDerivAt.clm_apply
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (k + 1))) (Fibre K)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℂ) _)).hasFDerivAt
    refine h.fderiv.trans ?_
    refine ContinuousLinearMap.ext fun v => ?_
    change Ring.inverse T v.2.2 + _ = Ring.inverse T v.2.2
    rw [add_eq_left]
    change (fderiv ℝ (fun q : LevelAmbient K k n =>
      Ring.inverse (twistOp γ (initCoords q.2.1))) p v) p.2.2 = 0
    rw [hw, map_zero]
  obtain ⟨c, hc⟩ := isUnit_twistOp γ (initCoords p.2.1)
  have hC : ∀ τ : LevelFrameSpace K k n, Φ.constraint x τ = Ring.inverse T τ.2.2 := fun τ => by
    change fderiv ℝ Φ.toFun p (angleLift p τ) = _
    rw [hd]
    rfl
  have hTi : ∀ z, Ring.inverse T (T z) = z := fun z => by
    change (Ring.inverse T * T) z = z
    rw [hT, ← hc, Ring.inverse_unit, Units.inv_mul]
    rfl
  have hiT : (Ring.inverse T).comp T = ContinuousLinearMap.id ℝ (Fibre K) :=
    ContinuousLinearMap.ext hTi
  have e₁ : (Φ.constraint x).comp ((ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin (k + 1)) × Fibre K))) = 0 :=
    ContinuousLinearMap.ext fun v => (hC _).trans (map_zero _)
  have e₂ : (Φ.constraint x).comp ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin (k + 1)) × Fibre K)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin (k + 1))) (Fibre K))) = 0 :=
    ContinuousLinearMap.ext fun v => (hC _).trans (map_zero _)
  have e₃ : (Φ.constraint x).comp ((ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin (k + 1)) × Fibre K)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin (k + 1))) (Fibre K))) =
      Ring.inverse T := ContinuousLinearMap.ext fun v => hC _
  have htr : transposeProd (Φ.constraint x) (ContinuousLinearMap.adjoint T (T w)) =
      (0, 0, T w) := by
    unfold transposeProd
    rw [e₁, e₂, e₃]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change ContinuousLinearMap.adjoint (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] Fibre K) _ = 0
      rw [map_zero]
      rfl
    · change ContinuousLinearMap.adjoint (0 : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] Fibre K) _ = 0
      rw [map_zero]
      rfl
    · change (ContinuousLinearMap.adjoint (Ring.inverse T)).comp
        (ContinuousLinearMap.adjoint T) (T w) = T w
      rw [← ContinuousLinearMap.adjoint_comp, show T.comp (Ring.inverse T) =
          ContinuousLinearMap.id ℝ (Fibre K) from ContinuousLinearMap.ext fun z => by
        change (T * Ring.inverse T) z = z
        rw [hT, ← hc, Ring.inverse_unit, Units.mul_inv]
        rfl, ContinuousLinearMap.adjoint_id]
      rfl
  have hb : (collarPoint a.1 : Target (k + 1) n).1.1 = p.2.1 := by
    rw [hp']
    rfl
  change rightInverseProd (Φ.constraint x) w = (0, 0, twistOp γ (initCoords _) w)
  rw [hb]
  exact rightInverseProd_eq (Φ.surjective_constraint x) ((hC _).trans (hTi w)) htr

theorem mfderiv_collarMap (a : collarDomain (k + 1) n (equatorBand k))
    (v : EuclideanSpace ℝ (Fin (k + 1 - 1)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) :
    Φ.pointDeriv (Φ.collarMap a) (mfderiv (collarModel (k + 1) n)
        (manifoldModel (k + n + 1)) Φ.collarMap a v) =
      mfderiv (collarModel (k + 1) n) 𝓘(ℝ, LevelAmbient K k n)
        (collarSource (K := K) (k := k) (n := n)) a v := by
  have h := mfderiv_comp (I' := manifoldModel (k + n + 1)) a
    ((Φ.contMDiff_point _).mdifferentiableAt (by simp))
    ((Φ.contMDiff_collarMap a).mdifferentiableAt (by simp))
  have e : Φ.point ∘ Φ.collarMap = collarSource (K := K) (k := k) (n := n) :=
    funext Φ.point_collarMap
  rw [e] at h
  exact (DFunLike.congr_fun h v).symm

theorem angleCoords_mfderiv_collarSource (a : collarDomain (k + 1) n (equatorBand k))
    (v : EuclideanSpace ℝ (Fin (k + 1 - 1)) × (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1)) :
    frameCoords K k n (angleCoords (collarSource (K := K) a)
        (mfderiv (collarModel (k + 1) n) 𝓘(ℝ, LevelAmbient K k n)
          (collarSource (K := K) (k := k) (n := n)) a v)) =
      (appendStab (k + 1) n (mfderiv (collarModel (k + 1) n)
          𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord a v) ∘
        Fin.cast (by omega : k + n + 1 = k + 1 + n), 0) := by
  set D := mfderiv (collarModel (k + 1) n) 𝓘(ℝ, LevelAmbient K k n)
    (collarSource (K := K) (k := k) (n := n)) a with hD
  have hS : MDifferentiableAt (collarModel (k + 1) n) 𝓘(ℝ, LevelAmbient K k n)
      (collarSource (K := K) (k := k) (n := n)) a :=
    (contMDiff_collarSource a).mdifferentiableAt (by simp)
  have chain : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (g : LevelAmbient K k n → G), DifferentiableAt ℝ g (collarSource a) →
      mfderiv (collarModel (k + 1) n) 𝓘(ℝ, G) (g ∘ collarSource (K := K)) a v =
        fderiv ℝ g (collarSource a) (D v) := by
    intro G _ _ g hg
    rw [mfderiv_comp (I' := 𝓘(ℝ, LevelAmbient K k n)) a hg.mdifferentiableAt hS,
      mfderiv_eq_fderiv]
    rfl
  set P : LevelAmbient K k n →L[ℝ] (Fin (k + 1) → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (k + 1) => ℝ).toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)) with hP
  set t : collarDomain (k + 1) n (equatorBand k) → (Fin n → ℝ) := fun a => a.1.2.1 with ht
  have htd : MDifferentiableAt (collarModel (k + 1) n) 𝓘(ℝ, Fin n → ℝ) t a := by
    have hv : ContMDiff (collarModel (k + 1) n)
        ((𝓡 (k + 1 - 1)).prod ((𝓘(ℝ, Fin n → ℝ)).prod (𝓡∂ 1))) ∞
        (Subtype.val : collarDomain (k + 1) n (equatorBand k) → _) := contMDiff_subtype_val
    exact ((contMDiff_fst.comp (contMDiff_snd.comp hv)) a).mdifferentiableAt (by simp)
  have hbd : MDifferentiableAt (collarModel (k + 1) n) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (P ∘ collarSource (K := K)) a :=
    P.differentiableAt.mdifferentiableAt.comp a hS
  have hcc : (collarCoord : collarDomain (k + 1) n (equatorBand k) → _) =
      fun a => ((P ∘ collarSource (K := K)) a, t a) := rfl
  have h₁ : mfderiv (collarModel (k + 1) n) 𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ))
      collarCoord a v = (P (D v), mfderiv (collarModel (k + 1) n) 𝓘(ℝ, Fin n → ℝ) t a v) := by
    have hd : MDifferentiableAt (collarModel (k + 1) n)
        𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ)) collarCoord a := by
      rw [hcc]
      exact hbd.prodMk_space htd
    have c₁ := mfderiv_comp (I' := 𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ))) a
      (ContinuousLinearMap.fst ℝ (Fin (k + 1) → ℝ) (Fin n → ℝ)).differentiableAt.mdifferentiableAt
      hd
    have c₂ := mfderiv_comp (I' := 𝓘(ℝ, (Fin (k + 1) → ℝ) × (Fin n → ℝ))) a
      (ContinuousLinearMap.snd ℝ (Fin (k + 1) → ℝ) (Fin n → ℝ)).differentiableAt.mdifferentiableAt
      hd
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at c₁ c₂
    refine Prod.ext ?_ (DFunLike.congr_fun c₂ v).symm
    refine (DFunLike.congr_fun c₁ v).symm.trans ?_
    change mfderiv (collarModel (k + 1) n) 𝓘(ℝ, Fin (k + 1) → ℝ) (P ∘ collarSource (K := K)) a v = _
    rw [chain _ P.differentiableAt, P.fderiv]
  have h₂ : ∀ i, ((D v).1 i / (collarSource (K := K) a).1 i).im / (2 * π) =
      mfderiv (collarModel (k + 1) n) 𝓘(ℝ, Fin n → ℝ) t a v i := by
    intro i
    set c : ℝ → ℂ := fun s => circleOf (s : AddCircle (1 : ℝ)) with hc
    have hcd : ∀ s : ℝ, HasDerivAt c (c s * (2 * π * Complex.I)) s := by
      intro s
      have h : HasDerivAt (fun s : ℝ => Complex.exp ((2 * π * s : ℝ) * Complex.I))
          (Complex.exp ((2 * π * s : ℝ) * Complex.I) * (2 * π * Complex.I)) s := by
        have h' : HasDerivAt (fun s : ℝ => ((2 * π * s : ℝ) : ℂ) * Complex.I)
            (2 * π * Complex.I) s := by
          have h'' := (((hasDerivAt_id s).const_mul (2 * π)).ofReal_comp).mul_const Complex.I
          simpa using h''
        exact h'.cexp
      simpa only [hc, circleOf_coe] using h
    set Q : LevelAmbient K k n →L[ℝ] ℂ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _) with hQ
    have e₁ : Q ∘ collarSource (K := K) = c ∘ ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin n => ℝ) i) ∘ t) := rfl
    have h₃ := chain Q Q.differentiableAt
    rw [Q.fderiv, e₁] at h₃
    have h₄ : MDifferentiableAt (collarModel (k + 1) n) 𝓘(ℝ, ℝ)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) ∘ t) a :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).differentiableAt
        |>.mdifferentiableAt.comp a htd
    have h₅ := mfderiv_comp (I' := 𝓘(ℝ, ℝ)) a (hcd _).differentiableAt.mdifferentiableAt h₄
    have h₆ := mfderiv_comp (I' := 𝓘(ℝ, Fin n → ℝ)) a
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).differentiableAt
        (x := t a)).mdifferentiableAt htd
    rw [h₅, h₆, mfderiv_eq_fderiv, mfderiv_eq_fderiv, (hcd _).hasFDerivAt.fderiv,
      ContinuousLinearMap.fderiv] at h₃
    set d := mfderiv (collarModel (k + 1) n) 𝓘(ℝ, Fin n → ℝ) t a v with hd
    change (d i : ℝ) • (c (a.1.2.1 i) * (2 * π * Complex.I)) = (D v).1 i at h₃
    have h₇ : (collarSource (K := K) a).1 i = c (a.1.2.1 i) := rfl
    have h₈ : c (a.1.2.1 i) ≠ 0 := circleOf_ne_zero _
    rw [h₇, ← h₃, Complex.real_smul]
    have e₂ : (d i : ℂ) * (c (a.1.2.1 i) * (2 * π * Complex.I)) / c (a.1.2.1 i) =
        ((d i * (2 * π) : ℝ) : ℂ) * Complex.I := by
      push_cast
      field_simp
    rw [e₂, Complex.im_ofReal_mul, Complex.I_im, mul_one, mul_div_cancel_right₀ _
      two_pi_pos.ne']
  refine Prod.ext ?_ ?_
  · rw [h₁]
    funext j
    change appendStab (k + 1) n (P (D v), fun i => ((D v).1 i / (collarSource (K := K) a).1 i).im /
      (2 * π)) (Fin.cast (by omega : k + n + 1 = k + 1 + n) j) = _
    rw [funext h₂]
    rfl
  · have h₃ : (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (k + 1))) (Fibre K)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℂ) _) (D v) = 0 := by
      have h := chain ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (k + 1))) (Fibre K)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℂ) _)) (ContinuousLinearMap.differentiableAt _)
      rw [ContinuousLinearMap.fderiv] at h
      rw [← h, show ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin (k + 1))) (Fibre K)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℂ) _)) ∘ collarSource (K := K) (k := k) (n := n) =
          fun _ => 0 from rfl, mfderiv_const]
      rfl
    change WithLp.ofLp (D v).2.2 = 0
    change (D v).2.2 = 0 at h₃
    rw [h₃]
    rfl

end LevelFunction

end Novikov.WallSurgery.Tori
