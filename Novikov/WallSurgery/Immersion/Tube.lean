module

public import Novikov.WallSurgery.Immersion.TubeFields
public import Novikov.WallSurgery.Immersion.Destabilize
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Bundle Novikov.WallSurgery.Smale
open Novikov.SmoothCobordism
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery

variable {d m n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

local notation "𝕍" => HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (m + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (m + 1))
local notation "𝕀" => tubeModel (d + 1) m

def IsMonoField (G : 𝔽 × 𝔽 → TangentBundle (closedModel n) M) : Prop :=
  ∀ x, IsMonoAt fun v => G (x, v)

def IsMonoOn (S : Set 𝕍) (G : TangentBundle 𝕀 𝕍 → TangentBundle (closedModel n) M) : Prop :=
  ∀ p ∈ S, IsMonoAt fun X : 𝔽 => G ⟨p, X⟩

def diskShrink (ε : ℝ) (w : 𝔽) : 𝔽 := (ε / √(1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) • w

theorem contDiff_diskShrink (ε : ℝ) : ContDiff ℝ ∞ (diskShrink (d := d) (m := m) ε) := by
  have h : ContDiff ℝ ∞ fun w : 𝔽 => √(1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) :=
    ((contDiff_const.add (contDiff_fst.norm_sq ℝ)).add (contDiff_snd.norm_sq ℝ)).sqrt
      fun w => by positivity
  exact (contDiff_const.div h fun w => by positivity).smul contDiff_id

theorem norm_diskShrink_lt {ε : ℝ} (hε : 0 < ε) (w : 𝔽) : ‖diskShrink ε w‖ < ε := by
  have h0 : (0 : ℝ) < 1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by positivity
  have hs : 0 < √(1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := Real.sqrt_pos.2 h0
  have h1 : ‖w‖ < √(1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := by
    rw [Prod.norm_def, max_lt_iff]
    constructor <;>
      exact Real.lt_sqrt_of_sq_lt (by nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖])
  rw [diskShrink, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_lt_iff₀ hs]
  exact mul_lt_mul_of_pos_left h1 hε

theorem injective_fderiv_diskShrink {ε : ℝ} (hε : 0 < ε) (w : 𝔽) :
    Injective (fderiv ℝ (diskShrink (d := d) (m := m) ε) w) := by
  set κ : 𝔽 → 𝔽 := fun u => (√(ε ^ 2 - ‖u.1‖ ^ 2 - ‖u.2‖ ^ 2))⁻¹ • u with hκ
  have key : ∀ w : 𝔽, ε ^ 2 - ‖(diskShrink ε w).1‖ ^ 2 - ‖(diskShrink ε w).2‖ ^ 2 =
      (ε / √(1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) ^ 2 := by
    intro w
    have h0 : (0 : ℝ) < 1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by positivity
    have hs : 0 < √(1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := Real.sqrt_pos.2 h0
    have h2 := Real.sq_sqrt h0.le
    simp only [diskShrink, Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    field_simp
    rw [h2]
    ring
  have hκσ : κ ∘ diskShrink ε = id := by
    funext w
    have h0 : (0 : ℝ) < 1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by positivity
    have hc : 0 < ε / √(1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := div_pos hε (Real.sqrt_pos.2 h0)
    change (√(ε ^ 2 - ‖(diskShrink ε w).1‖ ^ 2 - ‖(diskShrink ε w).2‖ ^ 2))⁻¹ • diskShrink ε w
      = w
    rw [key, Real.sqrt_sq hc.le]
    exact inv_smul_smul₀ hc.ne' w
  have hκd : DifferentiableAt ℝ κ (diskShrink ε w) := by
    have h0 : (0 : ℝ) < 1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by positivity
    have hc : 0 < (ε / √(1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)) ^ 2 :=
      pow_pos (div_pos hε (Real.sqrt_pos.2 h0)) 2
    rw [← key] at hc
    have h1 : ContDiffAt ℝ ∞ (fun u : 𝔽 => ε ^ 2 - ‖u.1‖ ^ 2 - ‖u.2‖ ^ 2) (diskShrink ε w) :=
      (contDiffAt_const.sub (contDiffAt_fst.norm_sq ℝ)).sub (contDiffAt_snd.norm_sq ℝ)
    exact (((h1.sqrt hc.ne').inv (Real.sqrt_pos.2 hc).ne').smul contDiffAt_id).differentiableAt
      (by simp)
  have h1 := fderiv_comp w hκd ((contDiff_diskShrink ε).differentiable (by simp) w)
  rw [hκσ, fderiv_id] at h1
  intro u v huv
  have h3 := DFunLike.congr_fun h1 u
  have h4 := DFunLike.congr_fun h1 v
  change u = _ at h3
  change v = _ at h4
  exact h3.trans ((congrArg (fderiv ℝ κ (diskShrink ε w)) huv).trans h4.symm)

theorem hasFDerivAt_diskShrink_zero (ε : ℝ) :
    HasFDerivAt (diskShrink (d := d) (m := m) ε) (ε • ContinuousLinearMap.id ℝ 𝔽) 0 := by
  have h : ContDiff ℝ ∞ fun w : 𝔽 => ε / √(1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) := by
    refine contDiff_const.div (((contDiff_const.add (contDiff_fst.norm_sq ℝ)).add
      (contDiff_snd.norm_sq ℝ)).sqrt fun w => by positivity) fun w => by positivity
  have h1 := ((h.differentiable (by simp) 0).hasFDerivAt).smul (hasFDerivAt_id (𝕜 := ℝ) (0 : 𝔽))
  refine h1.congr_fderiv ?_
  ext v <;> simp

variable [IsManifold (closedModel n) ∞ M]

theorem exists_chart_immersion [T2Space M] {F : 𝔽 × 𝔽 → TangentBundle (closedModel n) M}
    (hFc : Continuous F) (hF : IsMonoField F) :
    ∃ h₀ : 𝔽 → M, IsImmersionOn n h₀ univ ∧
      HomotopyThrough IsMonoField univ F (derivativeField h₀) := by
  obtain ⟨y, L₀, hL₀, h0⟩ := hF 0
  set e := extChartAt (closedModel n) y with he
  have het : e y ∈ e.target := mem_extChartAt_target y
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target y) _ het
  set T : (Fin n → ℝ) →L[ℝ] Fin n → ℝ := mfderiv (closedModel n) 𝓘(ℝ, Fin n → ℝ) e y with hT
  set S : (Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
    mfderiv 𝓘(ℝ, Fin n → ℝ) (closedModel n) e.symm (e y) with hS
  have hrange : range (closedModel n) = univ := (closedModel n).range_eq_univ
  have hST : ∀ u, S (T u) = u := by
    intro u
    have h1 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := closedModel n)
      (mem_extChartAt_source y)
    rw [hrange, mfderivWithin_univ] at h1
    exact DFunLike.congr_fun h1 u
  have hsymmInj : ∀ z ∈ e.target,
      Injective (mfderiv 𝓘(ℝ, Fin n → ℝ) (closedModel n) e.symm z) := by
    intro z hz
    have h1 := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := closedModel n) hz
    rw [hrange, mfderivWithin_univ] at h1
    intro a b hab
    have h3 := DFunLike.congr_fun h1 a
    have h4 := DFunLike.congr_fun h1 b
    change _ = a at h3
    change _ = b at h4
    exact h3.symm.trans
      ((congrArg (mfderiv (closedModel n) 𝓘(ℝ, Fin n → ℝ) e (e.symm z)) hab).trans h4)
  set L : 𝔽 →L[ℝ] Fin n → ℝ := T ∘L LinearMap.toContinuousLinearMap L₀ with hL
  have hLi : Injective L := by
    refine (Function.LeftInverse.injective (g := S) hST).comp ?_
    exact hL₀
  set ε : ℝ := r / (‖L‖ + 1) with hε
  have hL1 : 0 < ‖L‖ + 1 := by positivity
  have hε0 : 0 < ε := div_pos hr hL1
  set a : 𝔽 → Fin n → ℝ := fun w => e y + L (diskShrink ε w) with ha
  have ham : ∀ w, a w ∈ e.target := by
    intro w
    refine hball (mem_ball_iff_norm.2 ?_)
    have h1 : a w - e y = L (diskShrink ε w) := add_sub_cancel_left _ _
    rw [h1]
    calc ‖L (diskShrink ε w)‖ ≤ ‖L‖ * ‖diskShrink ε w‖ := L.le_opNorm _
      _ ≤ ‖L‖ * ε :=
        mul_le_mul_of_nonneg_left (norm_diskShrink_lt hε0 w).le (norm_nonneg _)
      _ < (‖L‖ + 1) * ε := mul_lt_mul_of_pos_right (lt_add_one _) hε0
      _ = r := mul_div_cancel₀ _ hL1.ne'
  have has : ContDiff ℝ ∞ a := contDiff_const.add (L.contDiff.comp (contDiff_diskShrink ε))
  set h₀ : 𝔽 → M := e.symm ∘ a with hh₀
  have hh₀s : ContMDiff 𝓘(ℝ, 𝔽) (closedModel n) ∞ h₀ := by
    refine fun w => ((contMDiffOn_extChartAt_symm y).contMDiffAt
      ((isOpen_extChartAt_target y).mem_nhds (ham w))).comp w has.contMDiff.contMDiffAt
  have hsymmd : ∀ w, MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (closedModel n) e.symm (a w) := fun w =>
    ((contMDiffOn_extChartAt_symm (n := ∞) y).contMDiffAt
      ((isOpen_extChartAt_target y).mem_nhds (ham w))).mdifferentiableAt (by simp)
  have had : ∀ w, HasFDerivAt a (L ∘L fderiv ℝ (diskShrink ε) w) w := fun w =>
    (L.hasFDerivAt.comp w
      ((contDiff_diskShrink ε).differentiable (by simp) w).hasFDerivAt).const_add (e y)
  have hd : ∀ w v, mfderiv 𝓘(ℝ, 𝔽) (closedModel n) h₀ w v =
      mfderiv 𝓘(ℝ, Fin n → ℝ) (closedModel n) e.symm (a w)
        (L (fderiv ℝ (diskShrink ε) w v)) := by
    intro w v
    have h1 := mfderiv_comp w (hsymmd w) (had w).differentiableAt.mdifferentiableAt
    refine (DFunLike.congr_fun h1 v).trans ?_
    change mfderiv 𝓘(ℝ, Fin n → ℝ) (closedModel n) e.symm (a w)
      (mfderiv 𝓘(ℝ, 𝔽) 𝓘(ℝ, Fin n → ℝ) a w v) = _
    refine congrArg _ ?_
    rw [mfderiv_eq_fderiv, (had w).fderiv]
    rfl
  have himm : IsImmersionOn n h₀ univ := by
    refine ⟨hh₀s.contMDiffOn, fun w _ u v huv => ?_⟩
    rw [hd, hd] at huv
    exact injective_fderiv_diskShrink hε0 w (hLi (hsymmInj _ (ham w) huv))
  have hσ0 : diskShrink (d := d) (m := m) ε 0 = 0 := smul_zero _
  have ha0 : a 0 = e y := by
    change e y + L (diskShrink ε 0) = e y
    rw [hσ0, map_zero, add_zero]
  have hbase0 : h₀ 0 = y := by
    change e.symm (a 0) = y
    rw [ha0]
    exact extChartAt_to_inv y
  have hd0 : ∀ v, mfderiv 𝓘(ℝ, 𝔽) (closedModel n) h₀ 0 v = ε • L₀ v := by
    intro v
    rw [hd, ha0, (hasFDerivAt_diskShrink_zero ε).fderiv]
    exact (congrArg S (L.map_smul ε (show 𝔽 from v))).trans
      ((S.map_smul ε _).trans (congrArg (fun z => ε • z) (hST (L₀ (show 𝔽 from v)))))
  have hder0 : ∀ v, derivativeField h₀ ((0 : 𝔽), v) = ⟨y, ε • L₀ v⟩ := fun v =>
    Bundle.TotalSpace.ext hbase0 (heq_of_eq (hd0 v))
  have hdc : Continuous (derivativeField (n := n) h₀) :=
    (hh₀s.continuous_tangentMap (by simp)).comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔽)).symm.continuous
  set F₀ : 𝔽 × 𝔽 → TangentBundle (closedModel n) M := fun w => ⟨y, L₀ w.2⟩ with hF₀
  set F₁ : 𝔽 × 𝔽 → TangentBundle (closedModel n) M := fun w => ⟨y, ε • L₀ w.2⟩ with hF₁
  have hmk : ∀ u : (unitInterval × (𝔽 × 𝔽)) → (Fin n → ℝ), Continuous u →
      Continuous fun w => (⟨y, u w⟩ : TangentBundle (closedModel n) M) := fun u hu =>
    (FiberBundle.continuous_totalSpaceMk (Fin n → ℝ) (TangentSpace (closedModel n)) y).comp hu
  have hL₀c : Continuous fun w : unitInterval × (𝔽 × 𝔽) => L₀ w.2.2 :=
    (LinearMap.continuous_of_finiteDimensional L₀).comp (continuous_snd.comp continuous_snd)
  have htc : Continuous fun w : unitInterval × (𝔽 × 𝔽) => (w.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have h1 : HomotopyThrough IsMonoField univ F F₀ := by
    refine ⟨⟨fun t w => F ((1 - (t : ℝ)) • w.1, w.2), ?_, fun t x => hF ((1 - (t : ℝ)) • x), ?_,
      ?_⟩⟩
    · exact (hFc.comp (((continuous_const.sub htc).smul
        (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))).continuousOn
    · intro w _
      simp only [Set.Icc.coe_zero, sub_zero, one_smul]
    · intro w _
      simp only [Set.Icc.coe_one, sub_self, zero_smul]
      exact h0 w.2
  have h2 : HomotopyThrough IsMonoField univ F₀ F₁ := by
    refine ⟨⟨fun t w => ⟨y, ((1 - (t : ℝ)) + t * ε) • L₀ w.2⟩, ?_, fun t x => ?_, ?_, ?_⟩⟩
    · exact (hmk _ (((continuous_const.sub htc).add (htc.mul continuous_const)).smul
        hL₀c)).continuousOn
    · have hc : (1 - (t : ℝ)) + t * ε ≠ 0 := by
        have ht0 := t.2.1
        have ht1 := t.2.2
        rcases ht0.lt_or_eq with h | h
        · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 ht1) (mul_pos h hε0)).ne'
        · rw [← h]
          norm_num
      exact ⟨y, ((1 - (t : ℝ)) + t * ε) • L₀, fun u v huv => hL₀
        (smul_right_injective (Fin n → ℝ) hc huv), fun _ => rfl⟩
    · intro w _
      simp only [Set.Icc.coe_zero, sub_zero, zero_mul, add_zero, one_smul, hF₀]
    · intro w _
      simp only [Set.Icc.coe_one, sub_self, one_mul, zero_add, hF₁]
  have h3 : HomotopyThrough IsMonoField univ F₁ (derivativeField h₀) := by
    refine ⟨⟨fun t w => derivativeField h₀ ((t : ℝ) • w.1, w.2), ?_, fun t x => ?_, ?_, ?_⟩⟩
    · exact (hdc.comp ((htc.smul (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd))).continuousOn
    · exact ⟨h₀ ((t : ℝ) • x), (mfderiv 𝓘(ℝ, 𝔽) (closedModel n) h₀ ((t : ℝ) • x)).toLinearMap,
        himm.injective_mfderiv _ (mem_univ _), fun _ => rfl⟩
    · intro w _
      simp only [Set.Icc.coe_zero, zero_smul]
      exact hder0 w.2
    · intro w _
      simp only [Set.Icc.coe_one, one_smul]
  exact ⟨h₀, himm, (h1.trans h2).trans h3⟩

def capRadial (ε τ : ℝ) (y : 𝔼 (m + 1)) : 𝔼 (m + 1) :=
  ((1 - τ) + τ * (ε * (√(1 + ‖y‖ ^ 2))⁻¹)) • y

def capRadialDeriv (ε τ : ℝ) (y v : 𝔼 (m + 1)) : 𝔼 (m + 1) :=
  ((1 - τ) + τ * (ε * (√(1 + ‖y‖ ^ 2))⁻¹)) • v -
    (τ * ε * ((√(1 + ‖y‖ ^ 2))⁻¹) ^ 3 * ⟪y, v⟫) • y

theorem hasFDerivAt_capRadial (ε τ : ℝ) (y : 𝔼 (m + 1)) :
    ∃ D : 𝔼 (m + 1) →L[ℝ] 𝔼 (m + 1), HasFDerivAt (capRadial ε τ) D y ∧
      ∀ v, D v = capRadialDeriv ε τ y v := by
  have h0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have hs : 0 < √(1 + ‖y‖ ^ 2) := Real.sqrt_pos.2 h0
  have h1 : HasFDerivAt (fun z : 𝔼 (m + 1) => 1 + ‖z‖ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_add 1
  have h2 := h1.sqrt h0.ne'
  have h3 := (hasDerivAt_inv hs.ne').comp_hasFDerivAt y h2
  have h4 := (((h3.const_mul ε).const_mul τ).const_add (1 - τ)).smul
    (hasFDerivAt_id (𝕜 := ℝ) y)
  refine ⟨_, h4, fun v => ?_⟩
  simp only [capRadialDeriv, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Function.comp_apply, id_eq,
    smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  match_scalars <;> field_simp

theorem injective_capRadialDeriv {ε τ : ℝ} (hε : 0 < ε) (hτ : τ ∈ unitInterval) (y : 𝔼 (m + 1)) :
    Injective (capRadialDeriv ε τ y) := by
  have h0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
  have hs : 0 < √(1 + ‖y‖ ^ 2) := Real.sqrt_pos.2 h0
  have hs2 := Real.sq_sqrt h0.le
  have hpos : ∀ a : ℝ, 0 < a → 0 < (1 - τ) + τ * (ε * a) := by
    intro a ha
    rcases hτ.1.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hτ.2) (mul_pos h (mul_pos hε ha))
    · rw [← h]
      norm_num
  set s := √(1 + ‖y‖ ^ 2) with hsd
  set c : ℝ := (1 - τ) + τ * (ε * s⁻¹) with hc
  set k : ℝ := τ * ε * (s⁻¹) ^ 3 with hk
  have hc0 : 0 < c := hpos _ (inv_pos.2 hs)
  have hck : 0 < c - k * ‖y‖ ^ 2 := by
    have h1 : ‖y‖ ^ 2 = s ^ 2 - 1 := by rw [hs2]; ring
    have h2 : c - k * ‖y‖ ^ 2 = (1 - τ) + τ * (ε * (s⁻¹) ^ 3) := by
      rw [h1, hc, hk]
      field_simp
      ring
    rw [h2]
    exact hpos _ (pow_pos (inv_pos.2 hs) 3)
  intro u v huv
  have hlin : ∀ a b : 𝔼 (m + 1), capRadialDeriv ε τ y (a - b) =
      capRadialDeriv ε τ y a - capRadialDeriv ε τ y b := by
    intro a b
    simp only [capRadialDeriv, inner_sub_right]
    module
  have h1 : capRadialDeriv ε τ y (u - v) = 0 := by rw [hlin, huv, sub_self]
  set z := u - v with hz
  change c • z - (k * ⟪y, z⟫) • y = 0 at h1
  have h2 := congrArg (fun a => ⟪y, a⟫) h1
  simp only [inner_sub_right, real_inner_smul_right, inner_zero_right,
    real_inner_self_eq_norm_sq] at h2
  have h3 : ⟪y, z⟫ * (c - k * ‖y‖ ^ 2) = 0 := by linear_combination h2
  have h4 : ⟪y, z⟫ = 0 := (mul_eq_zero.1 h3).resolve_right hck.ne'
  rw [h4, mul_zero, zero_smul, sub_zero] at h1
  exact sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left hc0.ne')

def capShrink (ε τ : ℝ) (p : 𝕍) : 𝕍 := (p.1, capRadial ε τ p.2)

def capShrinkT (ε τ : ℝ) (p : TangentBundle 𝕀 𝕍) : TangentBundle 𝕀 𝕍 :=
  ⟨capShrink ε τ p.proj,
    ((show 𝔽 from p.snd).1, capRadialDeriv ε τ p.proj.2 (show 𝔽 from p.snd).2)⟩

theorem contDiff_capRadial (ε τ : ℝ) : ContDiff ℝ ∞ (capRadial (m := m) ε τ) := by
  have h : ContDiff ℝ ∞ fun y : 𝔼 (m + 1) => √(1 + ‖y‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y => by positivity
  exact (contDiff_const.add (contDiff_const.mul (contDiff_const.mul
    (h.inv fun y => by positivity)))).smul contDiff_id

theorem contMDiff_capShrink (ε τ : ℝ) :
    ContMDiff 𝕀 𝕀 ∞ (capShrink (d := d) (m := m) ε τ) :=
  contMDiff_fst.prodMk ((contDiff_capRadial ε τ).contMDiff.comp contMDiff_snd)

theorem tangentMap_capShrink (ε τ : ℝ) (p : TangentBundle 𝕀 𝕍) :
    tangentMap 𝕀 𝕀 (capShrink ε τ) p = capShrinkT ε τ p := by
  obtain ⟨D, hD, hDv⟩ := hasFDerivAt_capRadial ε τ p.proj.2
  have h1 : mfderiv 𝕀 𝕀 (capShrink (d := d) (m := m) ε τ) p.proj =
      (mfderiv (𝓡 d) (𝓡 d) (id : HandleSphere (d + 1) → HandleSphere (d + 1)) p.proj.1).prodMap
        (mfderiv (𝓡 (m + 1)) (𝓡 (m + 1)) (capRadial ε τ) p.proj.2) :=
    mfderiv_prodMap (p := p.proj) (f := (id : HandleSphere (d + 1) → HandleSphere (d + 1)))
      (g := capRadial ε τ) mdifferentiableAt_id hD.differentiableAt.mdifferentiableAt
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderiv 𝕀 𝕀 (capShrink ε τ) p.proj p.snd =
    ((show 𝔽 from p.snd).1, capRadialDeriv ε τ p.proj.2 (show 𝔽 from p.snd).2)
  rw [h1, mfderiv_id, mfderiv_eq_fderiv, hD.fderiv]
  exact Prod.ext rfl (hDv _)

theorem capRadialDeriv_zero (ε : ℝ) (y v : 𝔼 (m + 1)) : capRadialDeriv ε 0 y v = v := by
  simp [capRadialDeriv]

theorem capRadial_zero (ε : ℝ) (y : 𝔼 (m + 1)) : capRadial ε 0 y = y := by
  simp [capRadial]

theorem capShrinkT_zero (ε : ℝ) (p : TangentBundle 𝕀 𝕍) : capShrinkT ε 0 p = p := by
  obtain ⟨⟨s, y⟩, X⟩ := p
  have h1 : capShrink ε 0 (s, y) = ((s, y) : 𝕍) := Prod.ext rfl (capRadial_zero ε y)
  refine Bundle.TotalSpace.ext h1 (heq_of_eq ?_)
  exact Prod.ext rfl (capRadialDeriv_zero ε y _)

theorem capShrink_one_mem {ε : ℝ} (hε : 0 < ε) (p : 𝕍) : capShrink ε 1 p ∈ capTube ε := by
  have h0 : (0 : ℝ) < 1 + ‖p.2‖ ^ 2 := by positivity
  have hs : 0 < √(1 + ‖p.2‖ ^ 2) := Real.sqrt_pos.2 h0
  change ‖capRadial ε 1 p.2‖ < ε
  have h1 : capRadial ε 1 p.2 = (ε * (√(1 + ‖p.2‖ ^ 2))⁻¹) • p.2 := by
    simp [capRadial]
  have h2 : ‖p.2‖ < √(1 + ‖p.2‖ ^ 2) := Real.lt_sqrt_of_sq_lt (lt_one_add _)
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc, inv_mul_eq_div]
  exact mul_lt_of_lt_one_right hε ((div_lt_one hs).2 h2)

theorem continuous_capShrinkT (ε : ℝ) :
    Continuous fun w : ℝ × TangentBundle 𝕀 𝕍 => capShrinkT ε w.1 w.2 := by
  set E := equivTangentBundleProd (𝓡 d) (HandleSphere (d + 1)) (𝓡 (m + 1)) (𝔼 (m + 1)) with hE
  have hEc : Continuous E := (contMDiff_equivTangentBundleProd (n := 0)).continuous
  have hE' : Continuous E.symm := (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
  set T := tangentBundleModelSpaceHomeomorph (𝓡 (m + 1)) with hT
  have h2 : Continuous fun w : ℝ × TangentBundle 𝕀 𝕍 => T (E w.2).2 :=
    T.continuous.comp (continuous_snd.comp (hEc.comp continuous_snd))
  have hy : Continuous fun w : ℝ × TangentBundle 𝕀 𝕍 => (T (E w.2).2).1 :=
    continuous_fst.comp h2
  have hv : Continuous fun w : ℝ × TangentBundle 𝕀 𝕍 => ((T (E w.2).2).2 : 𝔼 (m + 1)) :=
    continuous_snd.comp h2
  have hsq : Continuous fun w : ℝ × TangentBundle 𝕀 𝕍 =>
      (√(1 + ‖(show 𝔼 (m + 1) from (T (E w.2).2).1)‖ ^ 2))⁻¹ :=
    ((continuous_const.add ((continuous_norm.comp hy).pow 2)).sqrt).inv₀
      fun w => (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))).ne'
  have hc : Continuous fun w : ℝ × TangentBundle 𝕀 𝕍 => (1 - w.1) + w.1 *
      (ε * (√(1 + ‖(show 𝔼 (m + 1) from (T (E w.2).2).1)‖ ^ 2))⁻¹) :=
    (continuous_const.sub continuous_fst).add (continuous_fst.mul (continuous_const.mul hsq))
  have hr : Continuous fun w : ℝ × TangentBundle 𝕀 𝕍 =>
      capRadial ε w.1 (show 𝔼 (m + 1) from (T (E w.2).2).1) := hc.smul hy
  have hdr : Continuous fun w : ℝ × TangentBundle 𝕀 𝕍 =>
      capRadialDeriv ε w.1 (show 𝔼 (m + 1) from (T (E w.2).2).1)
        (show 𝔼 (m + 1) from (T (E w.2).2).2) :=
    (hc.smul hv).sub ((((continuous_fst.mul continuous_const).mul (hsq.pow 3)).mul
      (hy.inner hv)).smul hy)
  have h3 : Continuous fun w : ℝ × TangentBundle 𝕀 𝕍 =>
      T.symm ⟨capRadial ε w.1 (show 𝔼 (m + 1) from (T (E w.2).2).1),
        capRadialDeriv ε w.1 (show 𝔼 (m + 1) from (T (E w.2).2).1)
          (show 𝔼 (m + 1) from (T (E w.2).2).2)⟩ :=
    T.symm.continuous.comp (hr.prodMk hdr)
  exact hE'.comp ((continuous_fst.comp (hEc.comp continuous_snd)).prodMk h3)

theorem homotopic_of_homotopyThrough {Φ Ψ : BundleMonomorphism 𝕀 (closedModel n) 𝕍 M 0}
    (h : HomotopyThrough (IsMonoOn univ) univ (fun p => (Φ.toFun (p, 0)).1)
      (fun p => (Ψ.toFun (p, 0)).1)) : Φ.Homotopic Ψ := by
  obtain ⟨H, hc, hP, h0, h1⟩ := h.exists_family
  have hHc : Continuous fun w : unitInterval × TangentBundle 𝕀 𝕍 => H w.1 w.2 := by
    rw [univ_prod_univ] at hc
    exact continuousOn_univ.1 hc
  have hz : ∀ e : Fin 0 → ℝ, e = 0 := fun e => Subsingleton.elim _ _
  refine BundleMonomorphism.homotopic_of_family (fun w => (H w.1 w.2.1, w.2.2))
    ((hHc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
    (fun t x => (H t ⟨x, 0⟩).proj) (fun t x => ?_) (fun p => ?_) (fun p => ?_)
  · obtain ⟨y, L, hL, hH⟩ := hP t x (mem_univ _)
    have hbase : (H t ⟨x, 0⟩).proj = y := congrArg Bundle.TotalSpace.proj (hH 0)
    refine ⟨L.prodMap LinearMap.id, Prod.map_injective.2 ⟨hL, injective_id⟩, fun X w => ?_⟩
    refine Prod.ext ?_ rfl
    change H t ⟨x, X⟩ = ⟨(H t ⟨x, 0⟩).proj, L X⟩
    rw [hbase]
    exact hH X
  · obtain ⟨p, e⟩ := p
    obtain ⟨L, -, hL⟩ := Φ.linear p.proj
    refine Prod.ext (h0 (mem_univ p) |>.trans ?_) ?_
    · rw [hz e]
    · rw [hz e]
      exact Subsingleton.elim _ _
  · obtain ⟨p, e⟩ := p
    refine Prod.ext (h1 (mem_univ p) |>.trans ?_) ?_
    · rw [hz e]
    · exact Subsingleton.elim _ _

end Novikov.WallSurgery
