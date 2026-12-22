module

public import Novikov.WallSurgery.Odd.FingerTube

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (HandleSphere)

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

def slideTime (σ θ : ℝ) (v : V) : V :=
  (v.1, (1 - θ) * fingerTime (fingerTimeInv v.2.1 + fingerHeight (ballStretch (σ⁻¹ • v.1))) +
    θ * (v.2.1 + 4), v.2.2)

def slideDomain (σ : ℝ) : Set V := {v | ‖v.1‖ < σ ∧ -1 < v.2.1 ∧ v.2.1 < 5}

theorem norm_inv_smul_lt {σ : ℝ} (hσ : 0 < σ) {x : F₂} (hx : ‖x‖ < σ) : ‖σ⁻¹ • x‖ < 1 := by
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hσ.le, inv_mul_lt_iff₀ hσ, mul_one]
  exact hx

theorem contDiffAt_slideTime {σ : ℝ} (hσ : 0 < σ) {q : ℝ × V} (hq : q.2 ∈ slideDomain σ) :
    ContDiffAt ℝ ∞ (fun q : ℝ × V => slideTime σ q.1 q.2) q := by
  have h₁ : ContDiffAt ℝ ∞ (fun q : ℝ × V => q.2.1) q := contDiffAt_fst.comp q contDiffAt_snd
  have h₂ : ContDiffAt ℝ ∞ (fun q : ℝ × V => q.2.2.1) q :=
    contDiffAt_fst.comp q (contDiffAt_snd.comp q contDiffAt_snd)
  have h₃ : ContDiffAt ℝ ∞ (fun q : ℝ × V => q.2.2.2) q :=
    contDiffAt_snd.comp q (contDiffAt_snd.comp q contDiffAt_snd)
  have hT : ContDiffAt ℝ ∞ (fun q : ℝ × V => fingerTimeInv q.2.2.1) q :=
    ContDiffAt.comp q (g := fingerTimeInv) (f := fun q : ℝ × V => q.2.2.1)
      (contDiffAt_fingerTimeInv hq.2.1 hq.2.2) h₂
  have hH : ContDiffAt ℝ ∞
      (fun q : ℝ × V => fingerHeight (ballStretch (σ⁻¹ • q.2.1))) q :=
    ContDiffAt.comp q (g := fingerHeight)
      (f := fun q : ℝ × V => ballStretch (σ⁻¹ • q.2.1)) contDiff_fingerHeight.contDiffAt
      (ContDiffAt.comp q (g := ballStretch) (f := fun q : ℝ × V => σ⁻¹ • q.2.1)
        (contDiffAt_ballStretch (norm_inv_smul_lt hσ hq.1)) (h₁.const_smul σ⁻¹))
  exact h₁.prodMk ((((contDiffAt_const.sub contDiffAt_fst).mul
    (ContDiffAt.comp q (g := fingerTime) contDiff_fingerTime.contDiffAt (hT.add hH))).add
    (contDiffAt_fst.mul (h₂.add contDiffAt_const))).prodMk h₃)

theorem exists_hasDerivAt_fingerTime (t : ℝ) :
    ∃ c, 0 < c ∧ HasDerivAt fingerTime c t := by
  have h₁ : HasDerivAt (fun s => fingerSlope * s + fingerShift) fingerSlope t := by
    have h := ((hasDerivAt_id t).const_mul fingerSlope).add_const fingerShift
    rwa [mul_one] at h
  have h₂ := ((hasDerivAt_squash (fingerSlope * t + fingerShift)).comp t h₁).const_mul 3
  refine ⟨_, ?_, h₂.const_add 2⟩
  have h₃ := one_add_sq_pos (fingerSlope * t + fingerShift)
  have h₄ := fingerSlope_pos
  positivity

theorem exists_hasDerivAt_fingerTimeInv {s : ℝ} (h₁ : -1 < s) (h₂ : s < 5) :
    ∃ c, 0 < c ∧ HasDerivAt fingerTimeInv c s := by
  have hd : HasDerivAt fingerTimeInv (deriv fingerTimeInv s) s :=
    ((contDiffAt_fingerTimeInv h₁ h₂).differentiableAt (by simp)).hasDerivAt
  obtain ⟨c, hc, hf⟩ := exists_hasDerivAt_fingerTime (fingerTimeInv s)
  have hcomp := hf.comp s hd
  have hid : HasDerivAt (fingerTime ∘ fingerTimeInv) 1 s := by
    refine (hasDerivAt_id s).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ⟨h₁, h₂⟩] with y hy
    exact fingerTime_fingerTimeInv hy.1 hy.2
  have h := hcomp.unique hid
  refine ⟨_, ?_, hd⟩
  exact pos_of_mul_pos_right (by rw [h]; exact one_pos) hc.le

theorem injective_fderiv_slideTime {σ θ : ℝ} (hσ : 0 < σ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) {v : V}
    (hv : v ∈ slideDomain σ) : Injective (fderiv ℝ (slideTime σ θ) v) := by
  have hs : ContDiffAt ℝ ∞ (slideTime (k := k) σ θ) v :=
    (contDiffAt_slideTime hσ (q := (θ, v)) hv).comp v (contDiffAt_const.prodMk contDiffAt_id)
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  set L := fderiv ℝ (slideTime (k := k) σ θ) v with hL
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨a, b, c⟩ := x
  have h₁ : HasFDerivAt (fun y => (slideTime (k := k) σ θ y).1)
      (ContinuousLinearMap.fst ℝ F₂ (ℝ × F₂)) v := hasFDerivAt_fst
  have h₃ : HasFDerivAt (fun y => (slideTime (k := k) σ θ y).2.2)
      ((ContinuousLinearMap.snd ℝ ℝ F₂).comp (ContinuousLinearMap.snd ℝ F₂ (ℝ × F₂))) v :=
    (((ContinuousLinearMap.snd ℝ ℝ F₂).comp
      (ContinuousLinearMap.snd ℝ F₂ (ℝ × F₂))).hasFDerivAt)
  have e₁ := h₁.unique (hd.fst)
  have e₃ := h₃.unique (hd.snd.snd)
  have ha : a = 0 := by
    have h := congrArg (fun D => D (a, b, c)) e₁
    change a = (L (a, b, c)).1 at h
    rw [h, hx]
    rfl
  have hc : c = 0 := by
    have h := congrArg (fun D => D (a, b, c)) e₃
    change c = (L (a, b, c)).2.2 at h
    rw [h, hx]
    rfl
  subst ha hc
  set H := fingerHeight (ballStretch (σ⁻¹ • v.1)) with hH
  obtain ⟨p, hp, hpd⟩ := exists_hasDerivAt_fingerTimeInv hv.2.1 hv.2.2
  obtain ⟨q, hq, hqd⟩ := exists_hasDerivAt_fingerTime (fingerTimeInv v.2.1 + H)
  have hg : HasDerivAt (fun t => (1 - θ) * fingerTime (fingerTimeInv t + H) + θ * (t + 4))
      ((1 - θ) * (q * p) + θ * 1) v.2.1 :=
    ((hqd.comp v.2.1 (hpd.add_const H)).const_mul (1 - θ)).add
      (((hasDerivAt_id v.2.1).add_const 4).const_mul θ)
  have hpos : 0 < (1 - θ) * (q * p) + θ * 1 := by
    rw [mul_one]
    rcases hθ₁.lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (mul_pos hq hp)) hθ₀
    · rw [h, sub_self, zero_mul, zero_add]
      exact one_pos
  have hline : HasDerivAt (fun t : ℝ => v + t • (((0 : F₂), (1 : ℝ), (0 : F₂)) : V))
      (((0 : F₂), (1 : ℝ), (0 : F₂)) : V) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const (((0 : F₂), (1 : ℝ), (0 : F₂)) : V)).const_add v
    rwa [one_smul] at h
  have hv0 : v + (0 : ℝ) • (((0 : F₂), (1 : ℝ), (0 : F₂)) : V) = v := by
    rw [zero_smul, add_zero]
  have hcomp : HasDerivAt (fun t : ℝ => (slideTime σ θ
      (v + t • (((0 : F₂), (1 : ℝ), (0 : F₂)) : V))).2.1)
      (L (0, 1, 0)).2.1 0 := by
    have h := hd.snd.fst
    rw [← hv0] at h
    have h' := h.comp_hasDerivAt (0 : ℝ) hline
    exact h'
  have hg' : HasDerivAt (fun t : ℝ => (slideTime σ θ
      (v + t • (((0 : F₂), (1 : ℝ), (0 : F₂)) : V))).2.1)
      ((1 - θ) * (q * p) + θ * 1) 0 := by
    have hshift : HasDerivAt (fun t : ℝ => v.2.1 + t) 1 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).const_add v.2.1
      exact h
    have h0 : v.2.1 + 0 = v.2.1 := add_zero _
    rw [← h0] at hg
    have h := hg.comp (0 : ℝ) hshift
    rw [mul_one] at h
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    have e₁ : (v + t • (((0 : F₂), (1 : ℝ), (0 : F₂)) : V)).1 = v.1 := by
      change v.1 + t • (0 : F₂) = v.1
      rw [smul_zero, add_zero]
    have e₂ : (v + t • (((0 : F₂), (1 : ℝ), (0 : F₂)) : V)).2.1 = v.2.1 + t := by
      change v.2.1 + t * 1 = v.2.1 + t
      rw [mul_one]
    change (1 - θ) * fingerTime (fingerTimeInv (v + t • _).2.1 +
      fingerHeight (ballStretch (σ⁻¹ • (v + t • _).1))) + θ * ((v + t • _).2.1 + 4) = _
    rw [e₁, e₂]
    rfl
  have hu := hcomp.unique hg'
  have hb : b = 0 := by
    have e : (((0 : F₂), b, (0 : F₂)) : V) = b • (((0 : F₂), (1 : ℝ), (0 : F₂)) : V) := by
      rw [Prod.smul_mk, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
    have h := congrArg (fun y : V => y.2.1) hx
    change (L (0, b, 0)).2.1 = 0 at h
    rw [e, map_smul] at h
    change b * (L (0, 1, 0)).2.1 = 0 at h
    rw [hu] at h
    exact (mul_eq_zero.1 h).resolve_right hpos.ne'
  rw [hb]
  rfl

variable (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
  (m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k))

theorem injective_mfderiv_germParam {κ : ℝ} (hκ : κ ≠ 0) {p : S × F₁}
    (hp : p ∈ capDomain (m := k) true) :
    Injective (mfderiv (tubeModel (k + 1) k) 𝓘(ℝ, V) (germParam m κ) p) := by
  refine injective_mfderiv_of_leftInverseOn (g := germParamInv m κ)
    ((contMDiffAt_germParam m κ hp).mdifferentiableAt (by simp))
    ((contMDiffAt_germParamInv m κ ?_).mdifferentiableAt (n := ∞) (by simp))
    (eventually_of_mem ((isOpen_capDomain true).mem_nhds hp) fun q hq =>
      germParamInv_germParam m hκ hq)
  simp only [germParam, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]
  rw [capRadial_one_eq, inv_smul_smul₀ hκ]
  exact norm_ballSquash_lt_one _

theorem injective_mfderiv_chartTube (w : V) :
    Injective (mfderiv 𝓘(ℝ, V) (tubeModel (k + 1) k) (chartTube ℓ) w) := by
  refine injective_mfderiv_of_leftInverseOn (g := chartTubeInv ℓ)
    ((contMDiff_chartTube ℓ).mdifferentiableAt (by simp))
    ((contMDiffAt_chartTubeInv ℓ ?_).mdifferentiableAt (by simp))
    (Eventually.of_forall fun q => chartTubeInv_chartTube ℓ q)
  unfold chartTube
  exact capPar_mem_capDomain false (w.2.2, ℓ (w.1, w.2.1 - 3))

theorem contDiffAt_apply_right {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {F : A → B → C} {a : A} {b : B}
    (h : ContDiffAt ℝ ∞ (fun q : A × B => F q.1 q.2) (a, b)) : ContDiffAt ℝ ∞ (F a) b :=
  h.comp b (contDiffAt_const.prodMk contDiffAt_id)

theorem injective_mfderiv_comp_comp {E₁ H₁ X E₂ H₂ Y E₃ H₃ Z E₄ H₄ W : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] [TopologicalSpace X]
    [ChartedSpace H₁ X] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    [TopologicalSpace Y] [ChartedSpace H₂ Y] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [TopologicalSpace H₃] [TopologicalSpace Z] [ChartedSpace H₃ Z] [NormedAddCommGroup E₄]
    [NormedSpace ℝ E₄] [TopologicalSpace H₄] [TopologicalSpace W] [ChartedSpace H₄ W]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {I₃ : ModelWithCorners ℝ E₃ H₃} {I₄ : ModelWithCorners ℝ E₄ H₄} {f : X → Y} {g : Y → Z}
    {h : Z → W} {x : X} (hf : MDifferentiableAt I₁ I₂ f x)
    (hg : MDifferentiableAt I₂ I₃ g (f x)) (hh : MDifferentiableAt I₃ I₄ h (g (f x)))
    (i₁ : Injective (mfderiv I₁ I₂ f x)) (i₂ : Injective (mfderiv I₂ I₃ g (f x)))
    (i₃ : Injective (mfderiv I₃ I₄ h (g (f x)))) :
    Injective (mfderiv I₁ I₄ (fun z => h (g (f z))) x) := by
  have c₁ := mfderiv_comp x hg hf
  have c₂ := mfderiv_comp x (g := h) (f := g ∘ f) hh (hg.comp x hf)
  change Injective (mfderiv I₁ I₄ (h ∘ g ∘ f) x)
  rw [c₂, c₁]
  exact i₃.comp (i₂.comp i₁)

theorem injective_mfderiv_slide {σ θ κ : ℝ} (hσ : 0 < σ) (hκ : 0 < κ) (hθ₀ : 0 ≤ θ)
    (hθ₁ : θ ≤ 1) {p : S × F₁} (hp : p ∈ capDomain (m := k) true)
    (hd : germParam m κ p ∈ slideDomain σ) :
    Injective (mfderiv (tubeModel (k + 1) k) (tubeModel (k + 1) k)
      (fun p => chartTube ℓ (slideTime σ θ (germParam m κ p))) p) := by
  have h₁ : MDifferentiableAt (tubeModel (k + 1) k) 𝓘(ℝ, V) (germParam m κ) p :=
    (contMDiffAt_germParam m κ hp).mdifferentiableAt (by simp)
  have hs : ContDiffAt ℝ ∞ (slideTime (k := k) σ θ) (germParam m κ p) :=
    contDiffAt_apply_right (F := slideTime (k := k) σ)
      (contDiffAt_slideTime hσ (q := (θ, germParam m κ p)) hd)
  have h₂ : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (slideTime (k := k) σ θ) (germParam m κ p) :=
    (hs.differentiableAt (by simp)).mdifferentiableAt
  have i₂ : Injective (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (slideTime (k := k) σ θ) (germParam m κ p)) := by
    rw [mfderiv_eq_fderiv]
    exact injective_fderiv_slideTime hσ hθ₀ hθ₁ hd
  have h₃ : MDifferentiableAt 𝓘(ℝ, V) (tubeModel (k + 1) k) (chartTube ℓ)
      (slideTime σ θ (germParam m κ p)) :=
    (contMDiff_chartTube ℓ).mdifferentiableAt (by simp)
  exact injective_mfderiv_comp_comp (f := germParam m κ) (g := slideTime (k := k) σ θ)
    (h := chartTube ℓ) h₁ h₂ h₃ (injective_mfderiv_germParam m hκ.ne' hp) i₂
    (injective_mfderiv_chartTube ℓ _)

theorem chartShift_slide {σ : ℝ} (hσ : 0 < σ) {w : V} (hw : w ∈ chartOmega σ (0 : F₂) 0) :
    chartShift σ (0 : F₂) 0 (fingerShear 1 (chartShiftInv σ (0 : F₂) 0 w)) = slideTime σ 0 w := by
  obtain ⟨-, -, h₁, h₂⟩ := hw
  rw [smul_zero, sub_zero] at h₁ h₂
  have e : ∀ x : F₂, ‖x‖ < σ → σ • ballSquash (ballStretch (σ⁻¹ • x)) = x := fun x hx => by
    rw [ballSquash_ballStretch (norm_inv_smul_lt hσ hx), smul_inv_smul₀ hσ.ne']
  unfold chartShift fingerShear chartShiftInv slideTime
  simp only [smul_zero, sub_zero, add_zero, one_mul, zero_mul]
  rw [e _ h₁, e _ h₂]

end Novikov.WallSurgery.Odd
