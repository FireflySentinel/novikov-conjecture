module

public import Novikov.WallSurgery.Odd.HandleGerm
public import Novikov.WallSurgery.Odd.HandleSqueezeMoves
public import Novikov.WallSurgery.Odd.HandleConeSmooth
public import Novikov.WallSurgery.Odd.HandleBend
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

namespace Novikov.WallSurgery.Odd

universe u v

theorem dimH_preimage_le {V E E' W H M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup W] [NormedSpace ℝ W] [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] (J : ModelWithCorners ℝ E H) {Φ : V → M} {s : Set V} (hs : IsOpen s)
    (hΦ : ∀ u ∈ s, IsLocalDiffeomorphAt 𝓘(ℝ, V) J ∞ Φ u) (hinj : InjOn Φ s) {ψ : E' → M}
    (hψ : ContMDiff 𝓘(ℝ, E') J ∞ ψ) (L : V →L[ℝ] W) :
    dimH (L '' {u | u ∈ s ∧ ∃ x, Φ u = ψ x}) ≤ finrank ℝ E' := by
  classical
  set O : Set E' := {x | ψ x ∈ Φ '' s} with hO
  set g : E' → W := fun x => L (invFunOn Φ s (ψ x)) with hg
  have hinv : ∀ u ∈ s, ∀ x, Φ u = ψ x → invFunOn Φ s (ψ x) = u := by
    intro u hu x hx
    have h : ψ x ∈ Φ '' s := ⟨u, hu, hx⟩
    exact hinj (invFunOn_mem h) hu ((invFunOn_eq h).trans hx.symm)
  have e : L '' {u | u ∈ s ∧ ∃ x, Φ u = ψ x} = g '' O := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, ⟨hu, x, hx⟩, rfl⟩
      exact ⟨x, ⟨u, hu, hx⟩, congrArg L (hinv u hu x hx)⟩
    · rintro _ ⟨x, ⟨u, hu, hx⟩, rfl⟩
      exact ⟨u, ⟨hu, x, hx⟩, congrArg L (hinv u hu x hx).symm⟩
  rw [e]
  refine (dimH_image_le_of_locally_lipschitzOn fun x₀ hx₀ => ?_).trans
    ((dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank E'))
  obtain ⟨u₀, hu₀, h₀⟩ := hx₀
  have hd := hΦ u₀ hu₀
  set Ψ := hd.localInverse with hΨ
  have hsrc : ψ x₀ ∈ Ψ.source := h₀ ▸ hd.localInverse_mem_source
  have hΨ₀ : Ψ (ψ x₀) = u₀ := h₀ ▸ hd.localInverse_left_inv hd.localInverse_mem_target
  have hΨa : ContMDiffAt J 𝓘(ℝ, V) ∞ Ψ (ψ x₀) :=
    Ψ.contMDiffOn_toFun.contMDiffAt (Ψ.open_source.mem_nhds hsrc)
  have hc : ContDiffAt ℝ ∞ (fun x => L (Ψ (ψ x))) x₀ :=
    L.contDiff.contDiffAt.comp x₀ (contMDiffAt_iff_contDiffAt.1 (hΨa.comp x₀ (hψ x₀)))
  obtain ⟨C, t, ht, hC⟩ := (hc.of_le (by exact_mod_cast le_top)).exists_lipschitzOnWith
  have hev : ∀ᶠ x in 𝓝 x₀, ψ x ∈ Ψ.source ∧ Ψ (ψ x) ∈ s := by
    have h₁ : ∀ᶠ x in 𝓝 x₀, ψ x ∈ Ψ.source :=
      hψ.continuous.continuousAt.preimage_mem_nhds (Ψ.open_source.mem_nhds hsrc)
    have h₂ : ContinuousAt (fun x => Ψ (ψ x)) x₀ :=
      hΨa.continuousAt.comp hψ.continuous.continuousAt
    exact h₁.and (h₂.preimage_mem_nhds (hs.mem_nhds (by rw [hΨ₀]; exact hu₀)))
  refine ⟨C, t ∩ {x | ψ x ∈ Ψ.source ∧ Ψ (ψ x) ∈ s},
    mem_nhdsWithin_of_mem_nhds (inter_mem ht hev), ?_⟩
  have heq : ∀ x ∈ t ∩ {x | ψ x ∈ Ψ.source ∧ Ψ (ψ x) ∈ s}, g x = L (Ψ (ψ x)) := fun x hx =>
    congrArg L (hinv _ hx.2.2 x (hd.localInverse_right_inv hx.2.1))
  intro x hx y hy
  rw [heq x hx, heq y hy]
  exact hC hx.1 hy.1

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "e₀" => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1)))

theorem handleCenter_zero : handleCenter k 0 = 3 := by
  rw [handleCenter, PiLp.single_apply, ite_eq_left rfl]

theorem handleCenter_eq_smul : handleCenter k = (3 : ℝ) • e₀ := by
  refine PiLp.ext fun i => ?_
  rw [handleCenter, PiLp.smul_apply, PiLp.single_apply, PiLp.single_apply, smul_eq_mul]
  split_ifs <;> norm_num

def handleShift (k : ℕ) : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin k) :=
  (handleCenter k + handleCenter k, 0)

theorem polarMap_radial {p : F₁ × F₂} (c : S) {r : ℝ} (hr : 0 < r)
    (h : p.1 - handleCenter k = r • (c : F₁)) (h₂ : p.2 = 0) :
    polarMap k p = (c, (r - 1) • e₀) := by
  unfold polarMap
  rw [h, unitPoint_smul k hr, h₂, norm_smul, Real.norm_of_nonneg hr.le,
    mem_sphere_zero_iff_norm.1 c.2, mul_one, splitHead_symm_single]

theorem coe_basePoint : (basePoint k : F₁) = e₀ := rfl

theorem polarMap_axis {t : ℝ} (ht : t < 3) :
    polarMap k (t • e₀, (0 : F₂)) = (-basePoint k, (2 - t) • e₀) := by
  have h : (t • e₀ : F₁) - handleCenter k = (3 - t) • ((-basePoint k : S) : F₁) := by
    rw [coe_neg_sphere, coe_basePoint, handleCenter_eq_smul]
    module
  rw [polarMap_radial (p := (t • e₀, 0)) (-basePoint k) (by linarith : 0 < 3 - t) h rfl]
  congr 2
  ring

theorem polarMap_axis_shift {t : ℝ} (ht : -3 < t) :
    polarMap k ((t • e₀, (0 : F₂)) + handleShift k) = (basePoint k, (2 + t) • e₀) := by
  have h : ((t • e₀, (0 : F₂)) + handleShift k).1 - handleCenter k =
      (3 + t) • (basePoint k : F₁) := by
    change t • e₀ + (handleCenter k + handleCenter k) - handleCenter k = _
    rw [coe_basePoint, handleCenter_eq_smul]
    module
  rw [polarMap_radial (basePoint k) (by linarith : 0 < 3 + t) h (add_zero 0)]
  congr 2
  ring

theorem norm_normalize_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {z e : F}
    (hz : z ≠ 0) (he : ‖e‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖‖z‖⁻¹ • z - e‖ ≤ 2 * ‖z - r • e‖ / ‖z‖ := by
  have h0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : ‖z‖⁻¹ • z - e = ‖z‖⁻¹ • ((z - r • e) + (r - ‖z‖) • e) := by
    have h : (z - r • e) + (r - ‖z‖) • e = z - ‖z‖ • e := by module
    rw [h, smul_sub, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
  have h2 : |r - ‖z‖| ≤ ‖z - r • e‖ := by
    have h := abs_norm_sub_norm_le (r • e) z
    rwa [norm_smul, he, mul_one, Real.norm_of_nonneg hr, norm_sub_rev] at h
  rw [h1, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ?_ h0.le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  linarith

theorem coneSqueeze_polarMap_near (c : S) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) {p : F₁ × F₂}
    {x : F₁} (hp : p.1 - handleCenter k = (3 : ℝ) • (c : F₁) + x) (hx : ‖x‖ ≤ η / 10)
    (hy : ‖p.2‖ ≤ η / 10) : coneSqueeze k c η (polarMap k p) = polarMap k p := by
  have hc : ‖(c : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 c.2
  set z : F₁ := p.1 - handleCenter k with hz
  have hzx : z - (3 : ℝ) • (c : F₁) = x := by
    rw [hp, add_sub_cancel_left]
  have h3 : ‖(3 : ℝ) • (c : F₁)‖ = 3 := by
    rw [norm_smul, hc, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hzn : |‖z‖ - 3| ≤ η / 10 := by
    have h := abs_norm_sub_norm_le z ((3 : ℝ) • (c : F₁))
    rw [h3, hzx] at h
    exact h.trans hx
  obtain ⟨hz₁, hz₂⟩ := abs_le.1 hzn
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have ha : ‖(unitPoint k z : F₁) - c‖ ≤ η / 10 := by
    rw [coe_unitPoint k hz0]
    refine (norm_normalize_sub_le hz0 hc (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
    rw [hzx, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg x]
  set w : F₁ := (splitHead k).symm (‖z‖ - 1, p.2) with hw
  have hw2 : ‖w - (2 : ℝ) • e₀‖ ≤ 3 * η / 20 := by
    have e : w - (2 : ℝ) • e₀ = (splitHead k).symm (‖z‖ - 3, p.2) := by
      rw [← splitHead_symm_single, hw, ← map_sub]
      congr 1
      exact Prod.ext (by change ‖z‖ - 1 - 2 = ‖z‖ - 3; ring) (sub_zero _)
    rw [e]
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [norm_sq_splitHead_symm]
    have h₁ : (‖z‖ - 3) ^ 2 ≤ (η / 10) ^ 2 := sq_le_sq' hz₁ hz₂
    have h₂ : ‖p.2‖ ^ 2 ≤ (η / 10) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
    nlinarith [sq_nonneg η]
  have he : ‖(e₀ : F₁)‖ = 1 := by rw [PiLp.norm_single, norm_one]
  have h2 : ‖(2 : ℝ) • e₀‖ = 2 := by
    rw [norm_smul, he, mul_one, Real.norm_of_nonneg (by norm_num)]
  have hwn : |‖w‖ - 2| ≤ 3 * η / 20 := by
    have h := abs_norm_sub_norm_le w ((2 : ℝ) • e₀)
    rw [h2] at h
    exact h.trans hw2
  obtain ⟨hw₁, hw₃⟩ := abs_le.1 hwn
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hd : ‖‖w‖⁻¹ • w - e₀‖ ≤ η / 5 := by
    refine (norm_normalize_sub_le hw0 he (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine coneSqueeze_of_near k hη ?_ ?_
  · change ‖(unitPoint k z : F₁) - c‖ ^ 2 + ‖‖w‖⁻¹ • w - e₀‖ ^ 2 ≤ η ^ 2 / 4
    have h₁ : ‖(unitPoint k z : F₁) - c‖ ^ 2 ≤ (η / 10) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ha 2
    have h₂ : ‖‖w‖⁻¹ • w - e₀‖ ^ 2 ≤ (η / 5) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    nlinarith [sq_nonneg η]
  · change ‖w‖ ≤ 2 + 5 * η / 8
    linarith

theorem le_of_coneSqueeze_polarMap {c : S} {η : ℝ} (hη : 0 < η) {q u : F₁ × F₂}
    (hq : q.1 ≠ handleCenter k) (hu : u.1 ≠ handleCenter k)
    (h : coneSqueeze k c η (polarMap k q) = polarMap k u) (h1 : 1 < ‖u.1 - handleCenter k‖) :
    (u.1 0 < 3 → q.1 0 ≤ u.1 0) ∧ (3 < u.1 0 → u.1 0 ≤ q.1 0) := by
  set a : S := (polarMap k q).1 with ha
  set w : F₁ := (polarMap k q).2 with hw
  set s : ℝ := coneScale k c η a w with hs
  have hs0 : 0 < s := coneScale_pos k hη a w
  have hs1 : s ≤ 1 := coneScale_le_one k hη a w
  have hq' : polarInv k (a, w) = q := polarInv_polarMap k hq
  have h' : (a, s • w) = polarMap k u := h
  have hu' : polarInv k (a, s • w) = u := by rw [h', polarInv_polarMap k hu]
  have hq0 : q.1 0 = 3 + (1 + w 0) * (a : F₁) 0 := by
    rw [← hq']
    change handleCenter k 0 + (1 + w 0) * (a : F₁) 0 = _
    rw [handleCenter_zero]
  have hu0 : u.1 0 = 3 + (1 + s * w 0) * (a : F₁) 0 := by
    rw [← hu']
    change handleCenter k 0 + (1 + s * w 0) * (a : F₁) 0 = _
    rw [handleCenter_zero]
  have hsw : s * w 0 = ‖u.1 - handleCenter k‖ - 1 := by
    have e := congrArg (fun q : S × F₁ => q.2 0) h'
    dsimp only at e
    rwa [polarMap_snd_zero] at e
  have hw0 : 0 < w 0 := pos_of_mul_pos_right (by rw [hsw]; linarith) hs0.le
  have hkey : q.1 0 - u.1 0 = (1 - s) * w 0 * (a : F₁) 0 := by
    rw [hq0, hu0]
    ring
  have hpos : 0 < 1 + s * w 0 := by
    rw [hsw]
    linarith
  have hnn : 0 ≤ (1 - s) * w 0 := mul_nonneg (sub_nonneg.2 hs1) hw0.le
  constructor
  · intro h3
    have ha0 : (a : F₁) 0 ≤ 0 := by
      by_contra hc
      have h := mul_pos hpos (not_le.1 hc)
      linarith
    have h := mul_nonpos_of_nonneg_of_nonpos hnn ha0
    linarith
  · intro h3
    have ha0 : 0 ≤ (a : F₁) 0 := by
      by_contra hc
      have h := mul_neg_of_pos_of_neg hpos (not_le.1 hc)
      linarith
    have h := mul_nonneg hnn ha0
    linarith

def handleCap (c : S) : Set (S × F₁) :=
  range (fun a : S => (a, (0 : F₁))) ∪ (fun t : ℝ => (c, t • e₀)) '' Icc 0 2

theorem isCompact_handleCap (c : S) : IsCompact (handleCap c) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  exact (isCompact_range (continuous_id.prodMk continuous_const)).union
    (isCompact_Icc.image (continuous_const.prodMk (continuous_id.smul continuous_const)))

def tubeShrink (k : ℕ) (r : ℝ) (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) :
    HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) :=
  (p.1, (r / 2) • fibreStretch ((2 / r) • p.2))

theorem tubeShrink_of_norm_le {r : ℝ} (hr : 0 < r) {a : S} {v : F₁} (hv : ‖v‖ ≤ r / 2) :
    tubeShrink k r (a, v) = (a, v) := by
  have h : ‖(2 / r) • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one hr]
    linarith
  refine Prod.ext rfl ?_
  change (r / 2) • fibreStretch ((2 / r) • v) = v
  rw [fibreStretch_of_norm_le h, smul_smul, div_mul_div_cancel₀ (two_ne_zero),
    div_self hr.ne', one_smul]

theorem norm_tubeShrink_le {r : ℝ} (hr : 0 < r) (p : S × F₁) : ‖(tubeShrink k r p).2‖ ≤ r := by
  have h := norm_fibreStretch_le ((2 / r) • p.2)
  change ‖(r / 2) • fibreStretch ((2 / r) • p.2)‖ ≤ r
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ r / 2)
  linarith

theorem continuous_tubeShrink (r : ℝ) : Continuous (tubeShrink k r) := by
  have h : Continuous fun v : F₁ => (r / 2) • fibreStretch ((2 / r) • v) :=
    ((contDiff_fibreStretch (F := F₁)).comp (contDiff_const_smul (2 / r))).continuous.const_smul
      (r / 2)
  exact continuous_fst.prodMk (h.comp continuous_snd)

theorem isOpenEmbedding_tubeShrink {r : ℝ} (hr : 0 < r) : IsOpenEmbedding (tubeShrink k r) := by
  have h₁ : (2 / r : ℝ) ≠ 0 := by positivity
  have h₂ : (r / 2 : ℝ) ≠ 0 := by positivity
  exact IsOpenEmbedding.prodMap IsOpenEmbedding.id
    ((Homeomorph.smulOfNeZero (r / 2) h₂).isOpenEmbedding.comp
      (isOpenEmbedding_fibreStretch.comp (Homeomorph.smulOfNeZero (2 / r) h₁).isOpenEmbedding))

theorem isLocalDiffeomorph_tubeShrink {r : ℝ} (hr : 0 < r) :
    IsLocalDiffeomorph (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ (tubeShrink k r) := by
  have h₁ : (2 / r : ℝ) ≠ 0 := by positivity
  have h₂ : (r / 2 : ℝ) ≠ 0 := by positivity
  intro q
  have hc : ContDiff ℝ ∞ fun v : F₁ => (r / 2) • fibreStretch ((2 / r) • v) :=
    (contDiff_fibreStretch.comp (contDiff_const_smul (2 / r))).const_smul (r / 2)
  refine isLocalDiffeomorphAt_sphereFibre k
    (f := fun p => (r / 2) • fibreStretch ((2 / r) • p.2)) isOpen_univ (mem_univ _)
    (hc.contMDiff.comp contMDiff_snd).contMDiffOn ?_
  have h : HasFDerivAt (fun v : F₁ => (r / 2) • fibreStretch ((2 / r) • v))
      ((r / 2) • (fderiv ℝ (fibreStretch (F := F₁)) ((2 / r) • q.2)).comp
        ((2 / r) • ContinuousLinearMap.id ℝ F₁)) q.2 :=
    (((contDiff_fibreStretch (F := F₁)).differentiable (by simp)
      ((2 / r) • q.2)).hasFDerivAt.comp q.2 ((hasFDerivAt_id q.2).const_smul (2 / r))).const_smul
        (r / 2)
  rw [h.fderiv]
  intro x y hxy
  have h3 : (fderiv ℝ (fibreStretch (F := F₁)) ((2 / r) • q.2)) ((2 / r) • x) =
      (fderiv ℝ (fibreStretch (F := F₁)) ((2 / r) • q.2)) ((2 / r) • y) :=
    smul_right_injective F₁ h₂ hxy
  exact smul_right_injective F₁ h₁ (injective_fderiv_fibreStretch _ h3)

end Novikov.WallSurgery.Odd
