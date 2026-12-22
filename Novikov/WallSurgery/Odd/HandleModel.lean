module

public import Novikov.WallSurgery.Odd.TrivialTube

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair sphereSign FramingExtendsIn)
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)

universe u v

section Model

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

def swapHead : F₁ ≃ₗᵢ[ℝ] F₁ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 0 1)

def handleTube (c : F₁) (ρ : ℝ) : C(HandleSphere (k + 1) × F₁, F₁ × F₂) :=
  ⟨fun p => (c + (ρ + fibreHalf k (swapHead k p.2) 0) • (p.1 : F₁),
    (splitHead k (fibreHalf k (swapHead k p.2))).2), by
    have h : Continuous fun p : HandleSphere (k + 1) × F₁ => fibreHalf k (swapHead k p.2) :=
      (contDiff_fibreHalf (k := k)).continuous.comp ((swapHead k).continuous.comp continuous_snd)
    exact (continuous_const.add ((continuous_const.add
      ((PiLp.continuous_apply 2 _ 0).comp h)).smul
      (continuous_subtype_val.comp continuous_fst))).prodMk
      (continuous_snd.comp ((splitHead k).continuous.comp h))⟩

def handleCenter : F₁ := EuclideanSpace.single 0 3

def handleDomain : Opens (F₁ × F₂) :=
  ⟨{p | ‖p.1‖ < 7 ∧ 1 / 2 < ‖p.1 - handleCenter k‖ ∧ 1 / 2 < ‖p.1 + handleCenter k‖},
    (isOpen_lt continuous_fst.norm continuous_const).inter
      ((isOpen_lt continuous_const (continuous_fst.sub continuous_const).norm).inter
        (isOpen_lt continuous_const (continuous_fst.add continuous_const).norm))⟩

theorem norm_handleCenter : ‖handleCenter k‖ = 3 := by
  rw [handleCenter, PiLp.norm_single, Real.norm_of_nonneg (by norm_num)]

theorem abs_handleHeight_lt (v : F₁) : |fibreHalf k (swapHead k v) 0| < 1 / 2 := by
  have h := PiLp.norm_apply_le (fibreHalf k (swapHead k v)) 0
  rw [Real.norm_eq_abs] at h
  exact h.trans_lt (norm_fibreHalf_lt (k := k) _)

theorem norm_handleTube_sub (c : F₁) {ρ : ℝ} (hρ : 1 ≤ ρ) (p : HandleSphere (k + 1) × F₁) :
    ‖(handleTube k c ρ p).1 - c‖ = ρ + fibreHalf k (swapHead k p.2) 0 := by
  have h := abs_lt.1 (abs_handleHeight_lt k p.2)
  change ‖c + (ρ + fibreHalf k (swapHead k p.2) 0) • (p.1 : F₁) - c‖ = _
  rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
    Real.norm_of_nonneg (by linarith [h.1])]

theorem handleTube_left_mem (p : HandleSphere (k + 1) × F₁) :
    handleTube k (handleCenter k) 1 p ∈ handleDomain k := by
  have h := abs_lt.1 (abs_handleHeight_lt k p.2)
  have hn := norm_handleTube_sub k (handleCenter k) le_rfl p
  have hc := norm_handleCenter k
  set x := (handleTube k (handleCenter k) 1 p).1
  have h₁ := norm_le_norm_sub_add x (handleCenter k)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (handleCenter k) x (-handleCenter k)
  have h₃ : ‖handleCenter k - -handleCenter k‖ = 6 := by
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, hc]
    norm_num
  rw [h₃, norm_sub_rev (handleCenter k) x, sub_neg_eq_add] at h₂
  refine ⟨?_, ?_, ?_⟩
  · change ‖x‖ < 7
    linarith [h.2]
  · change 1 / 2 < ‖x - handleCenter k‖
    linarith [h.1]
  · change 1 / 2 < ‖x + handleCenter k‖
    linarith [h.2]

theorem handleTube_right_mem (p : HandleSphere (k + 1) × F₁) :
    handleTube k (-handleCenter k) 1 p ∈ handleDomain k := by
  have h := abs_lt.1 (abs_handleHeight_lt k p.2)
  have hn := norm_handleTube_sub k (-handleCenter k) le_rfl p
  have hc := norm_handleCenter k
  set x := (handleTube k (-handleCenter k) 1 p).1
  have h₁ := norm_le_norm_sub_add x (-handleCenter k)
  rw [norm_neg, hc] at h₁
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (-handleCenter k) x (handleCenter k)
  have h₃ : ‖-handleCenter k - handleCenter k‖ = 6 := by
    rw [← neg_add', norm_neg, ← two_smul ℝ, norm_smul, hc]
    norm_num
  rw [h₃, norm_sub_rev (-handleCenter k) x] at h₂
  refine ⟨?_, ?_, ?_⟩
  · change ‖x‖ < 7
    linarith [h.2]
  · change 1 / 2 < ‖x - handleCenter k‖
    linarith [h.2]
  · change 1 / 2 < ‖x + handleCenter k‖
    rw [← sub_neg_eq_add]
    linarith [h.1]

theorem handleTube_outer_mem (p : HandleSphere (k + 1) × F₁) :
    handleTube k 0 6 p ∈ handleDomain k := by
  have h := abs_lt.1 (abs_handleHeight_lt k p.2)
  have hn := norm_handleTube_sub k 0 (by norm_num : (1 : ℝ) ≤ 6) p
  have hc := norm_handleCenter k
  set x := (handleTube k 0 6 p).1
  rw [sub_zero] at hn
  have h₁ := norm_sub_norm_le x (handleCenter k)
  have h₂ := norm_sub_norm_le x (-handleCenter k)
  rw [norm_neg, sub_neg_eq_add] at h₂
  refine ⟨?_, ?_, ?_⟩
  · change ‖x‖ < 7
    linarith [h.2]
  · change 1 / 2 < ‖x - handleCenter k‖
    linarith [h.1]
  · change 1 / 2 < ‖x + handleCenter k‖
    linarith [h.1]

def leftTube : C(HandleSphere (k + 1) × F₁, handleDomain k) :=
  ⟨fun p => ⟨_, handleTube_left_mem k p⟩, (handleTube k _ _).continuous.subtype_mk _⟩

def rightTube : C(HandleSphere (k + 1) × F₁, handleDomain k) :=
  ⟨fun p => ⟨_, handleTube_right_mem k p⟩, (handleTube k _ _).continuous.subtype_mk _⟩

def outerTube : C(HandleSphere (k + 1) × F₁, handleDomain k) :=
  ⟨fun p => ⟨_, handleTube_outer_mem k p⟩, (handleTube k _ _).continuous.subtype_mk _⟩

end Model

section Derivative

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

def handleFibre (v : F₁) : F₁ := fibreHalf k (swapHead k v)

theorem contDiff_handleFibre : ContDiff ℝ ∞ (handleFibre k) :=
  (contDiff_fibreHalf (k := k)).comp (swapHead k).toContinuousLinearEquiv.contDiff

theorem handleFibre_zero : handleFibre k 0 = 0 := by
  rw [handleFibre, map_zero, fibreHalf_zero]

theorem injective_handleFibre : Injective (handleFibre k) :=
  (injective_fibreHalf (k := k)).comp (swapHead k).injective

theorem injective_fderiv_handleFibre (v : F₁) : Injective (fderiv ℝ (handleFibre k) v) := by
  have h : HasFDerivAt (handleFibre k) ((fderiv ℝ (fibreHalf k) (swapHead k v)).comp
      ((swapHead k).toContinuousLinearEquiv : F₁ →L[ℝ] F₁)) v :=
    (((contDiff_fibreHalf (k := k)).differentiable (by simp) (swapHead k v)).hasFDerivAt).comp v
      (swapHead k).toContinuousLinearEquiv.hasFDerivAt
  rw [h.fderiv]
  exact (injective_fderiv_fibreHalf (k := k) _).comp (swapHead k).injective

def sphereTangent (a : HandleSphere (k + 1)) : F₂ →L[ℝ] F₁ :=
  mvfderiv (𝓡 k) ((↑) : HandleSphere (k + 1) → F₁) a

theorem injective_sphereTangent (a : HandleSphere (k + 1)) : Injective (sphereTangent k a) :=
  have : Fact (Module.finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  injective_mvfderiv_subtypeVal_sphere (n := k) a

theorem inner_sphereTangent (a : HandleSphere (k + 1)) (u : F₂) :
    ⟪(a : F₁), sphereTangent k a u⟫ = 0 := by
  have : Fact (Module.finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h : sphereTangent k a u ∈ (ℝ ∙ (a : F₁))ᗮ :=
    (SetLike.ext_iff.1 (range_mvfderiv_subtypeVal (n := k) a) _).1 ⟨u, rfl⟩
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.1 h

theorem inner_self_sphere (a : HandleSphere (k + 1)) : ⟪(a : F₁), (a : F₁)⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 a.2, one_pow]

def handleDeriv (ρ : ℝ) (a : HandleSphere (k + 1)) (v : F₁) : (F₂ × F₁) →L[ℝ] (F₁ × F₂) :=
  ((ρ + handleFibre k v 0) • (sphereTangent k a).comp (ContinuousLinearMap.fst ℝ F₂ F₁) +
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).comp
        ((fderiv ℝ (handleFibre k) v).comp (ContinuousLinearMap.snd ℝ F₂ F₁))).smulRight
          (a : F₁)).prod
    ((ContinuousLinearMap.snd ℝ ℝ F₂).comp (((splitHead k : F₁ ≃L[ℝ] ℝ × F₂) :
      F₁ →L[ℝ] ℝ × F₂).comp ((fderiv ℝ (handleFibre k) v).comp
        (ContinuousLinearMap.snd ℝ F₂ F₁))))

theorem handleDeriv_apply (ρ : ℝ) (a : HandleSphere (k + 1)) (v : F₁) (u : F₂) (e : F₁) :
    handleDeriv k ρ a v (u, e) =
      ((ρ + handleFibre k v 0) • sphereTangent k a u +
          (fderiv ℝ (handleFibre k) v e 0) • (a : F₁),
        (splitHead k (fderiv ℝ (handleFibre k) v e)).2) := rfl

theorem hasMFDerivAt_handleTube (c : F₁) (ρ : ℝ) (a : HandleSphere (k + 1)) (v : F₁) :
    HasMFDerivAt (tubeModel (k + 1) k) 𝓘(ℝ, F₁ × F₂) (handleTube k c ρ) (a, v)
      (handleDeriv k ρ a v) := by
  have : Fact (Module.finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  set C : F₂ →L[ℝ] F₁ := sphereTangent k a with hC
  have hco : HasMFDerivAt (𝓡 k) 𝓘(ℝ, F₁) ((↑) : HandleSphere (k + 1) → F₁) a C :=
    ((contMDiff_coe_sphere (m := ∞) (n := k) (E := F₁) a).mdifferentiableAt (by simp)).hasMFDerivAt
  have h₁ := hco.comp (a, v) (hasMFDerivAt_fst (I' := 𝓡 (k + 1)) (x := (a, v)))
  have h₂ := hasMFDerivAt_snd (I := 𝓡 k) (I' := 𝓡 (k + 1)) (M := HandleSphere (k + 1))
    (M' := F₁) (x := (a, v))
  have h₃ : HasMFDerivAt (tubeModel (k + 1) k) 𝓘(ℝ, F₁ × F₁)
      (fun p : HandleSphere (k + 1) × F₁ => ((p.1 : F₁), p.2)) (a, v)
      ((C.comp (ContinuousLinearMap.fst ℝ _ F₁)).prod (ContinuousLinearMap.snd ℝ _ F₁)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact h₁.prodMk h₂
  set Dh : F₁ →L[ℝ] F₁ := fderiv ℝ (handleFibre k) v with hDh
  have hh : HasFDerivAt (fun p : F₁ × F₁ => handleFibre k p.2)
      (Dh.comp (ContinuousLinearMap.snd ℝ F₁ F₁)) ((a : F₁), v) := by
    have hDh' : HasFDerivAt (handleFibre k) Dh (((a : F₁), v) : F₁ × F₁).2 :=
      ((contDiff_handleFibre k).differentiable (by simp) v).hasFDerivAt
    exact hDh'.comp ((a : F₁), v) (hasFDerivAt_snd (𝕜 := ℝ) (E := F₁) (F := F₁))
  have hh₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).hasFDerivAt.comp ((a : F₁), v) hh
  have hfst := ((hh₀.const_add ρ).smul (hasFDerivAt_fst (𝕜 := ℝ) (E := F₁) (F := F₁)
    (p := ((a : F₁), v)))).const_add c
  have hsnd := ((splitHead k).hasFDerivAt.comp ((a : F₁), v) hh).snd
  have hg := (hfst.prodMk hsnd).hasMFDerivAt.comp (a, v) h₃
  exact hg

theorem injective_handleDeriv {ρ : ℝ} (hρ : 1 ≤ ρ) (a : HandleSphere (k + 1)) (v : F₁) :
    Injective (handleDeriv k ρ a v) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => ?_
  obtain ⟨u, e⟩ := q
  rw [handleDeriv_apply] at hq
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hq
  have h₀ := congrArg (fun y : F₁ => ⟪(a : F₁), y⟫) h₁
  simp only [Prod.fst_zero, inner_add_right, inner_smul_right, inner_sphereTangent,
    inner_self_sphere, mul_zero, zero_add, mul_one, inner_zero_right] at h₀
  have hd : fderiv ℝ (handleFibre k) v e = 0 := by
    refine (splitHead k).injective ?_
    rw [map_zero]
    exact Prod.ext h₀ h₂
  have he : e = 0 := injective_fderiv_handleFibre k v (by rw [hd, map_zero])
  change (ρ + handleFibre k v 0) • sphereTangent k a u +
    (fderiv ℝ (handleFibre k) v e 0) • (a : F₁) = 0 at h₁
  rw [h₀, zero_smul, add_zero] at h₁
  have hpos : ρ + handleFibre k v 0 ≠ 0 := by
    have h := abs_lt.1 (abs_handleHeight_lt k v)
    change -(1 / 2) < handleFibre k v 0 ∧ handleFibre k v 0 < 1 / 2 at h
    exact ne_of_gt (by linarith [h.1])
  have hu : u = 0 := injective_sphereTangent k a
    (by rw [(smul_eq_zero.1 h₁).resolve_left hpos, map_zero])
  exact Prod.ext hu he

theorem isLocalDiffeomorph_handleTube (c : F₁) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    IsLocalDiffeomorph (tubeModel (k + 1) k) 𝓘(ℝ, F₁ × F₂) ∞ (handleTube k c ρ) := by
  intro p
  obtain ⟨a, v⟩ := p
  have hs : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, F₁ × F₂) ∞ (handleTube k c ρ) := by
    have : Fact (Module.finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
    have h₁ : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, F₁) ∞
        fun p : HandleSphere (k + 1) × F₁ => (p.1 : F₁) :=
      (contMDiff_coe_sphere (m := ∞) (n := k) (E := F₁)).comp contMDiff_fst
    have h₂ : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, F₁) ∞
        fun p : HandleSphere (k + 1) × F₁ => handleFibre k p.2 :=
      (contDiff_handleFibre k).contMDiff.comp contMDiff_snd
    have h₃ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).contDiff.contMDiff.comp h₂
    have h₄ := (splitHead k).contDiff.contMDiff.comp h₂
    have h₅ := contDiff_snd.contMDiff.comp h₄
    exact (contMDiff_const.add ((contMDiff_const.add h₃).smul h₁)).prodMk_space h₅
  have hi := injective_handleDeriv k hρ a v
  have hr : Module.finrank ℝ (F₂ × F₁) = Module.finrank ℝ (F₁ × F₂) := by
    rw [Module.finrank_prod, Module.finrank_prod, add_comm]
  have hb : Bijective (handleDeriv k ρ a v : F₂ × F₁ →ₗ[ℝ] F₁ × F₂) :=
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 hi⟩
  set B : (F₂ × F₁) ≃L[ℝ] (F₁ × F₂) := (LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv
  exact Novikov.EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt isOpen_univ hs.contMDiffOn
    (mem_univ _) B (hasMFDerivAt_handleTube k c ρ a v)

def radialScale (s : ℝ) (a : HandleSphere (k + 1)) : F₁ →L[ℝ] F₁ :=
  s • ContinuousLinearMap.id ℝ F₁ - (s - 1) • (innerSL ℝ (a : F₁)).smulRight (a : F₁)

theorem radialScale_apply (s : ℝ) (a : HandleSphere (k + 1)) (x : F₁) :
    radialScale k s a x = s • x - (s - 1) • ⟪(a : F₁), x⟫ • (a : F₁) := rfl

theorem injective_radialScale {s : ℝ} (hs : s ≠ 0) (a : HandleSphere (k + 1)) :
    Injective (radialScale k s a) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  rw [radialScale_apply] at hx
  have h := congrArg (fun y : F₁ => ⟪(a : F₁), y⟫) hx
  simp only [inner_sub_right, inner_smul_right, inner_self_sphere, mul_one, inner_zero_right] at h
  have h0 : ⟪(a : F₁), x⟫ = 0 := by linear_combination h
  rw [h0, zero_smul, smul_zero, sub_zero] at hx
  exact (smul_eq_zero.1 hx).resolve_left hs

theorem radialScale_radialScale (s : ℝ) (a : HandleSphere (k + 1)) (x : F₁) :
    radialScale k s a (radialScale k s a x) =
      (s * s) • x - (s * s - 1) • ⟪(a : F₁), x⟫ • (a : F₁) := by
  have h : ⟪(a : F₁), radialScale k s a x⟫ = ⟪(a : F₁), x⟫ := by
    rw [radialScale_apply, inner_sub_right, inner_smul_right, inner_smul_right, inner_smul_right,
      inner_self_sphere]
    ring
  rw [radialScale_apply k s a (radialScale k s a x), h, radialScale_apply]
  module

def handleFrame : (F₁ × F₂) ≃ₗ[ℝ] F₂ × F₁ :=
  (modelSplit k).toLinearEquiv.trans (splitTube k)

def handleModelSign (ρ : ℝ) (a : HandleSphere (k + 1)) : ℤ :=
  SignType.sign (LinearMap.det ((handleFrame k).toLinearMap ∘ₗ
    (handleDeriv k ρ a 0).toLinearMap))

theorem handleModelSign_outer (a : HandleSphere (k + 1)) :
    handleModelSign k 6 a = handleModelSign k 1 a := by
  set N : (F₁ × F₂) →ₗ[ℝ] F₁ × F₂ :=
    (radialScale k (√6) a).toLinearMap.prodMap LinearMap.id with hN
  have hs : √6 * √6 = (6 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have hNi : Injective N := by
    have h : Injective (Prod.map (radialScale k (√6) a) (id : F₂ → F₂)) :=
      (injective_radialScale k (Real.sqrt_pos.2 (by norm_num)).ne' a).prodMap injective_id
    exact h
  have hdN : LinearMap.det N ≠ 0 :=
    (LinearEquiv.ofInjectiveEndo N hNi).isUnit_det'.ne_zero
  have hM : (handleDeriv k 6 a 0).toLinearMap = (N ∘ₗ N) ∘ₗ (handleDeriv k 1 a 0).toLinearMap := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨u, e⟩ := q
    change handleDeriv k 6 a 0 (u, e) = N (N (handleDeriv k 1 a 0 (u, e)))
    rw [handleDeriv_apply, handleDeriv_apply]
    refine Prod.ext ?_ rfl
    set t : ℝ := fderiv ℝ (handleFibre k) 0 e 0
    have hz : handleFibre k 0 0 = 0 := by rw [handleFibre_zero, PiLp.zero_apply]
    change (6 + handleFibre k 0 0) • sphereTangent k a u + t • (a : F₁) =
      radialScale k (√6) a (radialScale k (√6) a
        ((1 + handleFibre k 0 0) • sphereTangent k a u + t • (a : F₁)))
    have hi : ⟪(a : F₁), sphereTangent k a u + t • (a : F₁)⟫ = t := by
      rw [inner_add_right, inner_smul_right, inner_sphereTangent, inner_self_sphere]
      ring
    rw [radialScale_radialScale, hs, hz, add_zero, add_zero, one_smul, hi]
    module
  have h : (handleFrame k).toLinearMap ∘ₗ (handleDeriv k 6 a 0).toLinearMap =
      ((handleFrame k).toLinearMap ∘ₗ (N ∘ₗ N) ∘ₗ (handleFrame k).symm.toLinearMap) ∘ₗ
        ((handleFrame k).toLinearMap ∘ₗ (handleDeriv k 1 a 0).toLinearMap) := by
    rw [hM]
    refine LinearMap.ext fun q => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hpos : 0 < LinearMap.det (N ∘ₗ N) := by
    rw [LinearMap.det_comp]
    exact mul_self_pos.2 hdN
  unfold handleModelSign
  rw [h, LinearMap.det_comp, LinearMap.det_conj, sign_mul, sign_pos hpos, one_mul]

end Derivative

section Chart

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ} {z : Chains ℤ U.space (2 * k + 1)}
  {ι : Type}

structure HandleChart (P : DegreeOneNormalMap.{u} w U A ξ k z) (f : ι → FramedTube U P.map k)
    (i j : ι) where
  chart : C(handleDomain k, Cover U P.map)
  isSmoothOpenEmbedding : IsSmoothOpenEmbedding
    𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin k))
    (manifoldModel (2 * k + 1)) fun p => (chart p).1.1
  isInteriorPoint : ∀ p, (manifoldModel (2 * k + 1)).IsInteriorPoint (chart p).1.1
  left : f i = chart.comp (leftTube k)
  right : f j = chart.comp (rightTube k)
  avoid : ∀ l, l ≠ i → l ≠ j → ∀ p q, (chart p).1.1 ≠ (f l q).1.1

variable {P : DegreeOneNormalMap.{u} w U A ξ k z} {f : ι → FramedTube U P.map k} {i j : ι}

def HandleChart.sum [DecidableEq ι] (c : HandleChart P f i j) : ι → FramedTube U P.map k :=
  update f j (c.chart.comp (outerTube k))

end Chart

end Novikov.WallSurgery.Odd
