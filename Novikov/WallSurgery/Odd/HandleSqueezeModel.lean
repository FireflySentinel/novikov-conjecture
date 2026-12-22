module

public import Novikov.WallSurgery.Odd.HandleModel
public import Novikov.WallSurgery.Odd.FingerChart

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

theorem fibreRadius_le_self {t : ℝ} (ht : 0 ≤ t) : fibreRadius t ≤ t := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) ht
    (contDiff_fibreSpeed.continuous.intervalIntegrable 0 t)
    (intervalIntegrable_const (c := (1 : ℝ))) fun x _ => fibreSpeed_le_one x
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h
  exact h

theorem fibreRadius_lt (t : ℝ) : fibreRadius t < 4 :=
  (strictMono_fibreRadius (lt_add_one t)).trans_le (fibreRadius_le _)

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "e₀" => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1)))

theorem isLocalDiffeomorphAt_sphereFibre {f : S × F₁ → F₁} {q : S × F₁}
    {O : Set (S × F₁)} (hO : IsOpen O) (hq : q ∈ O)
    (hf : ContMDiffOn (tubeModel (k + 1) k) 𝓘(ℝ, F₁) ∞ f O)
    (hd : Injective (fderiv ℝ (fun w => f (q.1, w)) q.2)) :
    IsLocalDiffeomorphAt (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞
      (fun p => (p.1, f p)) q := by
  have hs : ContMDiffOn (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ (fun p => (p.1, f p)) O :=
    contMDiff_fst.contMDiffOn.prodMk hf
  have hfq : MDifferentiableAt (tubeModel (k + 1) k) 𝓘(ℝ, F₁) f q :=
    (hf.contMDiffAt (hO.mem_nhds hq)).mdifferentiableAt (by simp)
  set D : (F₂ × F₁) →L[ℝ] F₁ := mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, F₁) f q with hD
  have hder : HasMFDerivAt (tubeModel (k + 1) k) (tubeModel (k + 1) k) (fun p => (p.1, f p)) q
      ((ContinuousLinearMap.fst ℝ F₂ F₁).prod D) :=
    (hasMFDerivAt_fst (I := 𝓡 k) (I' := 𝓘(ℝ, F₁)) q).prodMk hfq.hasMFDerivAt
  have hfib : ∀ e : F₁, D (0, e) = fderiv ℝ (fun w => f (q.1, w)) q.2 e := by
    intro e
    have h₁ : HasMFDerivAt 𝓘(ℝ, F₁) (tubeModel (k + 1) k) (fun w : F₁ => ((q.1, w) : S × F₁)) q.2
        (ContinuousLinearMap.inr ℝ F₂ F₁) := by
      exact (hasMFDerivAt_const (I := 𝓘(ℝ, F₁)) (I' := 𝓡 k) q.1 q.2).prodMk
        (hasMFDerivAt_id q.2)
    have h₂ := hfq.hasMFDerivAt.comp q.2 h₁
    have h₃ : mfderiv 𝓘(ℝ, F₁) 𝓘(ℝ, F₁) (fun w => f (q.1, w)) q.2 =
        D.comp (ContinuousLinearMap.inr ℝ F₂ F₁) := h₂.mfderiv
    rw [mfderiv_eq_fderiv] at h₃
    exact (DFunLike.congr_fun h₃ e).symm
  have hi : Injective ((ContinuousLinearMap.fst ℝ F₂ F₁).prod D) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    obtain ⟨u, e⟩ := p
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hp
    change u = 0 at h₁
    change D (u, e) = 0 at h₂
    rw [h₁, hfib] at h₂
    exact Prod.ext h₁ (hd (h₂.trans (map_zero _).symm))
  have hb : Bijective (((ContinuousLinearMap.fst ℝ F₂ F₁).prod D : F₂ × F₁ →L[ℝ] F₂ × F₁) :
      F₂ × F₁ →ₗ[ℝ] F₂ × F₁) := ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  set L : (F₂ × F₁) ≃L[ℝ] (F₂ × F₁) := (LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv
  exact Novikov.EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt hO hs hq L hder

def fibreUnhalf (v : F₁) : F₁ := ballStretch ((1 / 4 : ℝ) • fibreStretch ((8 : ℝ) • v))

theorem norm_fibreUnhalf_arg (v : F₁) : ‖(1 / 4 : ℝ) • fibreStretch ((8 : ℝ) • v)‖ < 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have h := norm_fibreStretch_le ((8 : ℝ) • v)
  linarith

theorem ballSquash_fibreUnhalf (v : F₁) :
    ballSquash (fibreUnhalf k v) = (1 / 4 : ℝ) • fibreStretch ((8 : ℝ) • v) :=
  ballSquash_ballStretch (norm_fibreUnhalf_arg k v)

theorem injective_fibreUnhalf : Injective (fibreUnhalf k) := by
  intro v w h
  have h' := congrArg ballSquash h
  rw [ballSquash_fibreUnhalf, ballSquash_fibreUnhalf] at h'
  exact smul_right_injective F₁ (by norm_num : (8 : ℝ) ≠ 0)
    (injective_fibreStretch (smul_right_injective F₁ (by norm_num : (1 / 4 : ℝ) ≠ 0) h'))

theorem contDiff_fibreUnhalf : ContDiff ℝ ∞ (fibreUnhalf k) := by
  have h : ContDiff ℝ ∞ fun v : F₁ => (1 / 4 : ℝ) • fibreStretch ((8 : ℝ) • v) :=
    (contDiff_fibreStretch.comp (contDiff_const_smul (8 : ℝ))).const_smul (1 / 4 : ℝ)
  exact contDiff_iff_contDiffAt.2 fun v =>
    (contDiffAt_ballStretch (norm_fibreUnhalf_arg k v)).comp v h.contDiffAt

theorem injective_fderiv_fibreUnhalf (v : F₁) : Injective (fderiv ℝ (fibreUnhalf k) v) := by
  have h₁ : HasFDerivAt (fibreUnhalf k) (fderiv ℝ (fibreUnhalf k) v) v :=
    ((contDiff_fibreUnhalf k).differentiable (by simp) v).hasFDerivAt
  have h₂ := ((contDiff_ballSquash (E := F₁)).differentiable (by simp)
    (fibreUnhalf k v)).hasFDerivAt.comp v h₁
  have h₃ : HasFDerivAt (fun v : F₁ => (1 / 4 : ℝ) • fibreStretch ((8 : ℝ) • v))
      ((1 / 4 : ℝ) • (fderiv ℝ (fibreStretch (F := F₁)) ((8 : ℝ) • v)).comp
        ((8 : ℝ) • ContinuousLinearMap.id ℝ F₁)) v :=
    (((contDiff_fibreStretch (F := F₁)).differentiable (by simp)
      ((8 : ℝ) • v)).hasFDerivAt.comp v ((hasFDerivAt_id v).const_smul (8 : ℝ))).const_smul
        (1 / 4 : ℝ)
  have e : ballSquash ∘ fibreUnhalf k = fun v : F₁ => (1 / 4 : ℝ) • fibreStretch ((8 : ℝ) • v) :=
    funext (ballSquash_fibreUnhalf k)
  rw [e] at h₂
  have h := h₂.unique h₃
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx' := DFunLike.congr_fun h x
  rw [ContinuousLinearMap.comp_apply, hx, map_zero] at hx'
  have h4 : (fderiv ℝ (fibreStretch (F := F₁)) ((8 : ℝ) • v)) ((8 : ℝ) • x) = 0 :=
    (smul_eq_zero.1 hx'.symm).resolve_left (by norm_num : (1 / 4 : ℝ) ≠ 0)
  have h5 := injective_fderiv_fibreStretch ((8 : ℝ) • v) (h4.trans (map_zero _).symm)
  exact (smul_eq_zero.1 h5).resolve_left (by norm_num : (8 : ℝ) ≠ 0)

theorem fibreUnhalf_fibreHalf {v : F₁} (hv : ‖v‖ ≤ 1 / 4) :
    fibreUnhalf k (fibreHalf k v) = v := by
  have e : fibreHalf k v = (1 / 2 : ℝ) • ballSquash v := by
    rw [fibreHalf, ballSquash, smul_smul, mul_inv]
    congr 1
    ring
  have hn : ‖ballSquash v‖ ≤ 1 / 4 := by
    rw [ballSquash, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ ?_)).trans hv
    exact Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
  have h8 : ‖(8 : ℝ) • fibreHalf k v‖ ≤ 1 := by
    rw [e, smul_smul, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  rw [fibreUnhalf, fibreStretch_of_norm_le h8, smul_smul, e, smul_smul]
  norm_num
  exact ballStretch_ballSquash v

theorem fibreUnhalf_zero : fibreUnhalf k 0 = 0 := by
  have h := fibreUnhalf_fibreHalf k (v := 0) (by rw [norm_zero]; norm_num)
  rwa [fibreHalf_zero] at h

def fibreTwist (q : S × F₁) : S × F₁ := (q.1, swapHead k (fibreUnhalf k q.2))

theorem isLocalDiffeomorph_fibreTwist :
    IsLocalDiffeomorph (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ (fibreTwist k) := by
  intro q
  have hc : ContDiff ℝ ∞ fun w => swapHead k (fibreUnhalf k w) :=
    (swapHead k).toContinuousLinearEquiv.contDiff.comp (contDiff_fibreUnhalf k)
  refine isLocalDiffeomorphAt_sphereFibre k (f := fun p => swapHead k (fibreUnhalf k p.2))
    isOpen_univ (mem_univ _) (hc.contMDiff.comp contMDiff_snd).contMDiffOn ?_
  have h : HasFDerivAt (fun w => swapHead k (fibreUnhalf k w))
      (((swapHead k).toContinuousLinearEquiv : F₁ →L[ℝ] F₁).comp
        (fderiv ℝ (fibreUnhalf k) q.2)) q.2 :=
    (swapHead k).toContinuousLinearEquiv.hasFDerivAt.comp q.2
      ((contDiff_fibreUnhalf k).differentiable (by simp) q.2).hasFDerivAt
  rw [h.fderiv]
  exact (swapHead k).injective.comp (injective_fderiv_fibreUnhalf k q.2)

theorem injective_fibreTwist : Injective (fibreTwist k) := fun p q h => by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  exact Prod.ext h₁ (injective_fibreUnhalf k ((swapHead k).injective h₂))

theorem fibreTwist_zero (a : S) : fibreTwist k (a, 0) = (a, 0) := by
  refine Prod.ext rfl ?_
  change swapHead k (fibreUnhalf k 0) = 0
  rw [fibreUnhalf_zero, map_zero]

theorem fibreTwist_handleFibre (a : S) {v : F₁} (hv : ‖v‖ ≤ 1 / 4) :
    fibreTwist k (a, handleFibre k v) = (a, v) := by
  refine Prod.ext rfl ?_
  change swapHead k (fibreUnhalf k (fibreHalf k (swapHead k v))) = v
  rw [fibreUnhalf_fibreHalf k (by rwa [LinearIsometryEquiv.norm_map])]
  refine PiLp.ext fun i => ?_
  change v (Equiv.swap 0 1 (Equiv.swap 0 1 i)) = v i
  rw [Equiv.swap_apply_self]

def unitPoint (z : F₁) : S :=
  if h : z = 0 then basePoint k else
    ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm h)⟩

theorem coe_unitPoint {z : F₁} (hz : z ≠ 0) : (unitPoint k z : F₁) = ‖z‖⁻¹ • z := by
  rw [unitPoint, dite_eq_right hz]

theorem unitPoint_smul {r : ℝ} (hr : 0 < r) (a : S) : unitPoint k (r • (a : F₁)) = a := by
  have ha : (a : F₁) ≠ 0 := ne_zero_of_mem_unit_sphere a
  refine Subtype.ext ?_
  rw [coe_unitPoint k (smul_ne_zero hr.ne' ha), norm_smul, Real.norm_of_nonneg hr.le,
    mem_sphere_zero_iff_norm.1 a.2, mul_one, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

theorem smul_unitPoint {z : F₁} (hz : z ≠ 0) : ‖z‖ • (unitPoint k z : F₁) = z := by
  rw [coe_unitPoint k hz, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]

theorem contMDiffAt_unitPoint {z : F₁} (hz : z ≠ 0) :
    ContMDiffAt 𝓘(ℝ, F₁) (𝓡 k) ∞ (unitPoint k) z := by
  have : Fact (Module.finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  set O : TopologicalSpace.Opens F₁ := ⟨{0}ᶜ, isOpen_compl_singleton⟩ with hO
  have hne : ∀ x : O, (x : F₁) ≠ 0 := fun x => x.2
  have hf : ContMDiff 𝓘(ℝ, F₁) 𝓘(ℝ, F₁) ∞ fun x : O => ‖(x : F₁)‖⁻¹ • (x : F₁) := by
    intro x
    have h : ContDiffAt ℝ ∞ (fun y : F₁ => ‖y‖⁻¹ • y) (x : F₁) :=
      ((contDiffAt_norm ℝ (hne x)).inv (norm_ne_zero_iff.2 (hne x))).smul contDiffAt_id
    exact h.contMDiffAt.comp x contMDiff_subtype_val.contMDiffAt
  have hg := hf.codRestrict_sphere (n := k) fun x =>
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hne x))
  have h : ContMDiffAt 𝓘(ℝ, F₁) (𝓡 k) ∞ (fun x : O => unitPoint k (x : F₁)) ⟨z, hz⟩ := by
    refine (hg ⟨z, hz⟩).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    exact Subtype.ext (coe_unitPoint k (hne x))
  exact contMDiffAt_subtype_iff.1 h

theorem splitHead_apply_fst (w : F₁) : (splitHead k w).1 = w 0 := rfl

theorem splitHead_symm_zero (t : ℝ) (y : F₂) : (splitHead k).symm (t, y) 0 = t := by
  rw [← splitHead_apply_fst, ContinuousLinearEquiv.apply_symm_apply]

theorem splitHead_symm_tail (t : ℝ) (y : F₂) : (splitHead k ((splitHead k).symm (t, y))).2 = y := by
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem norm_sq_splitHead (w : F₁) : ‖w‖ ^ 2 = w 0 ^ 2 + ‖(splitHead k w).2‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  rfl

theorem norm_sq_splitHead_symm (t : ℝ) (y : F₂) :
    ‖(splitHead k).symm (t, y)‖ ^ 2 = t ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_sq_splitHead, splitHead_symm_zero, splitHead_symm_tail]

theorem splitHead_symm_single (t : ℝ) : (splitHead k).symm (t, 0) = t • e₀ := by
  refine (splitHead k).injective ?_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · rw [splitHead_apply_fst, PiLp.smul_apply, PiLp.single_apply, ite_eq_left rfl, smul_eq_mul,
      mul_one]
  · change (0 : ℝ) = (t • e₀ : F₁) i.succ
    rw [PiLp.smul_apply, PiLp.single_apply, ite_eq_right (Fin.succ_ne_zero i), smul_zero]

def polarMap (p : F₁ × F₂) : S × F₁ :=
  (unitPoint k (p.1 - handleCenter k), (splitHead k).symm (‖p.1 - handleCenter k‖ - 1, p.2))

def polarInv (q : S × F₁) : F₁ × F₂ :=
  (handleCenter k + (1 + q.2 0) • (q.1 : F₁), (splitHead k q.2).2)

theorem polarMap_snd_zero (p : F₁ × F₂) :
    (polarMap k p).2 0 = ‖p.1 - handleCenter k‖ - 1 := splitHead_symm_zero k _ _

theorem polarInv_polarMap {p : F₁ × F₂} (hp : p.1 ≠ handleCenter k) :
    polarInv k (polarMap k p) = p := by
  refine Prod.ext ?_ (splitHead_symm_tail k _ _)
  change handleCenter k + (1 + (polarMap k p).2 0) •
    (unitPoint k (p.1 - handleCenter k) : F₁) = p.1
  rw [polarMap_snd_zero, add_sub_cancel, smul_unitPoint k (sub_ne_zero.2 hp), add_sub_cancel]

theorem polarMap_polarInv {q : S × F₁} (hq : -1 < q.2 0) : polarMap k (polarInv k q) = q := by
  have hr : 0 < 1 + q.2 0 := by linarith
  have h : (polarInv k q).1 - handleCenter k = (1 + q.2 0) • (q.1 : F₁) :=
    add_sub_cancel_left _ _
  refine Prod.ext ?_ ?_
  · change unitPoint k ((polarInv k q).1 - handleCenter k) = q.1
    rw [h, unitPoint_smul k hr]
  · change (splitHead k).symm (‖(polarInv k q).1 - handleCenter k‖ - 1, (splitHead k q.2).2) = q.2
    rw [h, norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.1 q.1.2, mul_one,
      add_sub_cancel_left]
    exact (splitHead k).symm_apply_apply q.2

theorem polarInv_fst_ne {q : S × F₁} (hq : -1 < q.2 0) : (polarInv k q).1 ≠ handleCenter k := by
  intro h
  have h' : (1 + q.2 0) • (q.1 : F₁) = 0 := by
    have e : (polarInv k q).1 - handleCenter k = (1 + q.2 0) • (q.1 : F₁) :=
      add_sub_cancel_left _ _
    rw [← e, h, sub_self]
  rcases smul_eq_zero.1 h' with h'' | h''
  · linarith
  · exact ne_zero_of_mem_unit_sphere q.1 h''

theorem contMDiff_polarInv :
    ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, F₁ × F₂) ∞ (polarInv k) := by
  have : Fact (Module.finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h₁ : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, F₁) ∞ fun q : S × F₁ => (q.1 : F₁) :=
    (contMDiff_coe_sphere (m := ∞) (n := k) (E := F₁)).comp contMDiff_fst
  have h₂ : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, ℝ) ∞ fun q : S × F₁ => q.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (k + 1))).contDiff.contMDiff.comp contMDiff_snd
  have h₃ : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, F₂) ∞ fun q : S × F₁ => (splitHead k q.2).2 :=
    (contDiff_snd.comp (splitHead k).contDiff).contMDiff.comp contMDiff_snd
  exact (contMDiff_const.add ((contMDiff_const.add h₂).smul h₁)).prodMk_space h₃

theorem contMDiffAt_polarMap {p : F₁ × F₂} (hp : p.1 ≠ handleCenter k) :
    ContMDiffAt 𝓘(ℝ, F₁ × F₂) (tubeModel (k + 1) k) ∞ (polarMap k) p := by
  have hz : p.1 - handleCenter k ≠ 0 := sub_ne_zero.2 hp
  have h₁ : ContDiffAt ℝ ∞ (fun q : F₁ × F₂ => q.1 - handleCenter k) p :=
    contDiffAt_fst.sub contDiffAt_const
  have h₂ : ContDiffAt ℝ ∞
      (fun q : F₁ × F₂ => (splitHead k).symm (‖q.1 - handleCenter k‖ - 1, q.2)) p :=
    (splitHead k).symm.contDiff.contDiffAt.comp p
      (((h₁.norm ℝ hz).sub contDiffAt_const).prodMk contDiffAt_snd)
  exact ((contMDiffAt_unitPoint k hz).comp p h₁.contMDiffAt).prodMk h₂.contMDiffAt

def polarDiffeomorph : PartialDiffeomorph 𝓘(ℝ, F₁ × F₂) (tubeModel (k + 1) k) (F₁ × F₂)
    (S × F₁) ∞ where
  toFun := polarMap k
  invFun := polarInv k
  source := {p | p.1 ≠ handleCenter k}
  target := {q | -1 < q.2 0}
  map_source' p hp := by
    change -1 < (polarMap k p).2 0
    rw [polarMap_snd_zero]
    linarith [norm_pos_iff.2 (sub_ne_zero.2 hp)]
  map_target' q hq := polarInv_fst_ne k hq
  left_inv' p hp := polarInv_polarMap k hp
  right_inv' q hq := polarMap_polarInv k hq
  open_source := isOpen_ne_fun continuous_fst continuous_const
  open_target := isOpen_lt continuous_const
    ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
  contMDiffOn_toFun p hp := (contMDiffAt_polarMap k hp).contMDiffWithinAt
  contMDiffOn_invFun := (contMDiff_polarInv k).contMDiffOn

theorem isLocalDiffeomorphAt_polarMap {p : F₁ × F₂} (hp : p.1 ≠ handleCenter k) :
    IsLocalDiffeomorphAt 𝓘(ℝ, F₁ × F₂) (tubeModel (k + 1) k) ∞ (polarMap k) p :=
  (polarDiffeomorph k).isLocalDiffeomorphAt _ _ _ hp

theorem isLocalDiffeomorphAt_polarInv {q : S × F₁} (hq : -1 < q.2 0) :
    IsLocalDiffeomorphAt (tubeModel (k + 1) k) 𝓘(ℝ, F₁ × F₂) ∞ (polarInv k) q :=
  (polarDiffeomorph k).symm.isLocalDiffeomorphAt _ _ _ hq

end Novikov.WallSurgery.Odd
