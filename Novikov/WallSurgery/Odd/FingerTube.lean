module

public import Novikov.WallSurgery.Odd.FingerGerm

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

theorem injective_mfderiv_of_leftInverseOn {E₁ H₁ X E₂ H₂ Y : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [TopologicalSpace H₁] [TopologicalSpace X] [ChartedSpace H₁ X]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] [TopologicalSpace Y]
    [ChartedSpace H₂ Y] {I : ModelWithCorners ℝ E₁ H₁} {J : ModelWithCorners ℝ E₂ H₂} {f : X → Y}
    {g : Y → X} {x : X} (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J I g (f x))
    (h : ∀ᶠ y in 𝓝 x, g (f y) = y) : Injective (mfderiv I J f x) := by
  have h1 := mfderiv_comp x hg hf
  have h2 : (g ∘ f) =ᶠ[𝓝 x] id := h
  rw [h2.mfderiv_eq, mfderiv_id] at h1
  intro a b hab
  have h3 := DFunLike.congr_fun h1 a
  have h4 := DFunLike.congr_fun h1 b
  change a = _ at h3
  change b = _ at h4
  exact h3.trans ((congrArg (mfderiv J I g (f x)) hab).trans h4.symm)

section Model

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

local notation "𝕀" => tubeModel (k + 1) k

variable (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
  (m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k))

variable (σ κ : ℝ) (x1 z1 : EuclideanSpace ℝ (Fin k))

def fingerMap (s : ℝ) (p : S × F₁) : S × F₁ :=
  chartTube ℓ (chartShift σ x1 z1 (fingerShear s (chartShiftInv σ x1 z1 (germParam m κ p))))

def fingerDomain : Set (S × F₁) :=
  {p | p ∈ capDomain (m := k) true ∧ germParam m κ p ∈ chartOmega σ x1 z1}

def fingerMapInv (s : ℝ) (q : S × F₁) : S × F₁ :=
  germParamInv m κ (chartShift σ x1 z1 (fingerShear (-s) (chartShiftInv σ x1 z1 (chartTubeInv ℓ q))))

theorem isOpen_fingerDomain : IsOpen (fingerDomain m σ κ x1 z1) := by
  have h : ContinuousOn (germParam (k := k) m κ) (capDomain (m := k) true) := fun p hp =>
    (contMDiffAt_germParam m κ hp).continuousAt.continuousWithinAt
  exact h.isOpen_inter_preimage (isOpen_capDomain true) (isOpen_chartOmega σ x1 z1)

variable {σ κ x1 z1}

theorem contMDiffAt_fingerMap (hσ : 0 < σ) (s : ℝ) {p : S × F₁}
    (hp : p ∈ fingerDomain m σ κ x1 z1) :
    ContMDiffAt 𝕀 𝕀 ∞ (fingerMap ℓ m σ κ x1 z1 s) p := by
  have h1 := contMDiffAt_germParam m κ hp.1
  have h2 := (contDiffAt_chartShiftInv hσ hp.2).contMDiffAt.comp p h1
  have h3 := (contDiff_fingerShear (k := k) s).contMDiff.contMDiffAt.comp p h2
  have h4 := (contDiff_chartShift σ x1 z1).contMDiff.contMDiffAt.comp p h3
  exact (contMDiff_chartTube ℓ _).comp p h4

theorem fingerMap_of_height_eq_zero (hσ : 0 < σ) (s : ℝ) {p : S × F₁}
    (hp : p ∈ fingerDomain m σ κ x1 z1)
    (h : fingerHeight (chartShiftInv σ x1 z1 (germParam m κ p)).1 = 0) :
    fingerMap ℓ m σ κ x1 z1 s p = chartTube ℓ (germParam m κ p) := by
  rw [fingerMap, fingerShear_of_height_eq_zero s h, chartShift_chartShiftInv hσ hp.2]

theorem fingerMap_zero (hσ : 0 < σ) {p : S × F₁} (hp : p ∈ fingerDomain m σ κ x1 z1) :
    fingerMap ℓ m σ κ x1 z1 0 p = chartTube ℓ (germParam m κ p) := by
  have h : fingerShear 0 (chartShiftInv σ x1 z1 (germParam m κ p)) =
      chartShiftInv σ x1 z1 (germParam m κ p) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change _ + 0 * _ = _
    rw [zero_mul, add_zero]
  rw [fingerMap, h, chartShift_chartShiftInv hσ hp.2]

theorem injOn_fingerMap (hσ : 0 < σ) (hκ : κ ≠ 0) (s : ℝ) :
    InjOn (fingerMap ℓ m σ κ x1 z1 s) (fingerDomain m σ κ x1 z1) := by
  intro p hp p' hp' h
  have h1 := injective_chartTube ℓ h
  have h2 := congrArg (chartShiftInv σ x1 z1) h1
  rw [chartShiftInv_chartShift hσ, chartShiftInv_chartShift hσ] at h2
  have h3 := congrArg (fingerShear (-s)) h2
  rw [fingerShear_fingerShear, fingerShear_fingerShear] at h3
  have h4 := congrArg (chartShift σ x1 z1) h3
  rw [chartShift_chartShiftInv hσ hp.2, chartShift_chartShiftInv hσ hp'.2] at h4
  have h5 := congrArg (germParamInv m κ) h4
  rwa [germParamInv_germParam m hκ hp.1, germParamInv_germParam m hκ hp'.1] at h5

theorem fingerMapInv_fingerMap (hσ : 0 < σ) (hκ : 0 < κ) (s : ℝ) {q : S × F₁}
    (hq : q ∈ fingerDomain m σ κ x1 z1) :
    fingerMapInv ℓ m σ κ x1 z1 s (fingerMap ℓ m σ κ x1 z1 s q) = q := by
  unfold fingerMapInv fingerMap
  rw [chartTubeInv_chartTube, chartShiftInv_chartShift hσ, fingerShear_fingerShear,
    chartShift_chartShiftInv hσ hq.2, germParamInv_germParam m hκ.ne' hq.1]

theorem chartShift_mem_chartOmega (hσ : 0 < σ) (v : V) :
    chartShift σ x1 z1 v ∈ chartOmega σ x1 z1 := by
  have hn : ∀ v : F₂, ‖σ • ballSquash v‖ < σ := fun v => by
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
    exact mul_lt_of_lt_one_right hσ (norm_ballSquash_lt_one v)
  have e1 : (chartShift σ x1 z1 v).1 - (1 - (chartShift σ x1 z1 v).2.1 / 3) • x1 =
      σ • ballSquash v.1 := add_sub_cancel_right _ _
  have e2 : (chartShift σ x1 z1 v).2.2 - ((chartShift σ x1 z1 v).2.1 / 3) • z1 =
      σ • ballSquash v.2.2 := add_sub_cancel_right _ _
  exact ⟨(fingerTime_mem _).1, (fingerTime_mem _).2, e1.symm ▸ hn _, e2.symm ▸ hn _⟩

theorem mdifferentiableAt_fingerMapInv (hσ : 0 < σ) (hκ : 0 < κ) (s : ℝ) {p : S × F₁}
    (hp : p ∈ fingerDomain m σ κ x1 z1) :
    MDifferentiableAt 𝕀 𝕀 (fingerMapInv ℓ m σ κ x1 z1 s) (fingerMap ℓ m σ κ x1 z1 s p) := by
  obtain ⟨v, hv⟩ : ∃ v, v = fingerShear s (chartShiftInv σ x1 z1 (germParam m κ p)) := ⟨_, rfl⟩
  have hF : fingerMap ℓ m σ κ x1 z1 s p = chartTube ℓ (chartShift σ x1 z1 v) := by
    rw [hv]
    rfl
  have hdom : chartTube ℓ (chartShift σ x1 z1 v) ∈ capDomain (m := k) false :=
    capPar_mem_capDomain false ((chartShift σ x1 z1 v).2.2,
      ℓ ((chartShift σ x1 z1 v).1, (chartShift σ x1 z1 v).2.1 - 3))
  have h1 := contMDiffAt_chartTubeInv ℓ hdom
  have e1 : chartTubeInv ℓ (chartTube ℓ (chartShift σ x1 z1 v)) = chartShift σ x1 z1 v :=
    chartTubeInv_chartTube ℓ _
  have h2 : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (chartShiftInv σ x1 z1)
      (chartTubeInv ℓ (chartTube ℓ (chartShift σ x1 z1 v))) := by
    rw [e1]
    exact (contDiffAt_chartShiftInv hσ (chartShift_mem_chartOmega hσ v)).contMDiffAt
  have h3 := h2.comp _ h1
  have h4 := (contDiff_fingerShear (k := k) (-s)).contMDiff.contMDiffAt.comp _ h3
  have h5 := (contDiff_chartShift σ x1 z1).contMDiff.contMDiffAt.comp _ h4
  have e2 : chartShift σ x1 z1 (fingerShear (-s) (chartShiftInv σ x1 z1
      (chartTubeInv ℓ (chartTube ℓ (chartShift σ x1 z1 v))))) = germParam m κ p := by
    rw [e1, chartShiftInv_chartShift hσ, hv, fingerShear_fingerShear,
      chartShift_chartShiftInv hσ hp.2]
  have h6 : ContMDiffAt 𝓘(ℝ, V) 𝕀 ∞ (germParamInv m κ) (chartShift σ x1 z1 (fingerShear (-s)
      (chartShiftInv σ x1 z1 (chartTubeInv ℓ (chartTube ℓ (chartShift σ x1 z1 v)))))) := by
    rw [e2]
    refine contMDiffAt_germParamInv m κ ?_
    have e3 : κ⁻¹ • m.symm ((germParam m κ p).2.1, (germParam m κ p).2.2) = ballSquash p.2 := by
      have e4 : m.symm ((germParam m κ p).2.1, (germParam m κ p).2.2) = capRadial κ 1 p.2 :=
        m.symm_apply_apply _
      rw [e4, capRadial_one_eq, inv_smul_smul₀ hκ.ne']
    rw [e3]
    exact norm_ballSquash_lt_one _
  rw [hF]
  have h7 : ContMDiffAt 𝓘(ℝ, V) 𝕀 ∞ (germParamInv m κ)
      ((chartShift σ x1 z1 ∘ fingerShear (-s) ∘ chartShiftInv σ x1 z1 ∘ chartTubeInv ℓ)
        (chartTube ℓ (chartShift σ x1 z1 v))) := h6
  exact (h7.comp _ h5).mdifferentiableAt (by simp)

theorem injective_mfderiv_fingerMap (hσ : 0 < σ) (hκ : 0 < κ) (s : ℝ) {p : S × F₁}
    (hp : p ∈ fingerDomain m σ κ x1 z1) :
    Injective (mfderiv 𝕀 𝕀 (fingerMap ℓ m σ κ x1 z1 s) p) :=
  injective_mfderiv_of_leftInverseOn
    ((contMDiffAt_fingerMap ℓ m hσ s hp).mdifferentiableAt (by simp))
    (mdifferentiableAt_fingerMapInv ℓ m hσ hκ s hp)
    (eventually_of_mem ((isOpen_fingerDomain m σ κ x1 z1).mem_nhds hp) fun _ hq =>
      fingerMapInv_fingerMap ℓ m hσ hκ s hq)

end Model

end Novikov.WallSurgery.Odd
