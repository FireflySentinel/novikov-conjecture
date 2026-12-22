module

public import Novikov.WallSurgery.Odd.HandleCone

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "e₀" => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1)))

theorem contDiffAt_coneScale_fibre (c : S) (η : ℝ) (a : S) {w : F₁} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun v => coneCap (coneRadius k c η a v) η ‖v‖ / ‖v‖) w := by
  have hn : ContDiffAt ℝ ∞ (fun v : F₁ => ‖v‖) w := contDiffAt_norm ℝ hw
  have hn0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have hd : ContDiffAt ℝ ∞ (fun v : F₁ => ‖v‖⁻¹ • v) w := (hn.inv hn0).smul contDiffAt_id
  have hz : ContDiffAt ℝ ∞ (fun v : F₁ =>
      (1 - (‖(a : F₁) - c‖ ^ 2 + ‖‖v‖⁻¹ • v - e₀‖ ^ 2) / η ^ 2) * (4 / 3)) w :=
    (contDiffAt_const.sub ((contDiffAt_const.add
      ((hd.sub contDiffAt_const).norm_sq ℝ)).div_const _)).mul contDiffAt_const
  have hs : ContDiffAt ℝ ∞ (fun v => coneGate k c η a v) w :=
    Real.smoothTransition.contDiff.contDiffAt.comp w hz
  have hR : ContDiffAt ℝ ∞ (fun v => coneRadius k c η a v - η / 2) w :=
    (contDiffAt_const.add (contDiffAt_const.mul hs)).sub contDiffAt_const
  have hq : ContDiffAt ℝ ∞ (fun v : F₁ => (‖v‖ - (coneRadius k c η a v - η / 2)) / (η / 8)) w :=
    (hn.sub hR).div_const _
  have hf : ContDiffAt ℝ ∞
      (fun v : F₁ => fibreRadius ((‖v‖ - (coneRadius k c η a v - η / 2)) / (η / 8))) w :=
    contDiff_fibreRadius.contDiffAt.comp w hq
  have ht : ContDiffAt ℝ ∞ (fun v => coneCap (coneRadius k c η a v) η ‖v‖) w :=
    hR.add (contDiffAt_const.mul hf)
  exact ht.div hn hn0

theorem contMDiffAt_coneGate (c : S) (η : ℝ) {q : S × F₁} (h0 : q.2 ≠ 0) :
    ContMDiffAt (tubeModel (k + 1) k) 𝓘(ℝ, ℝ) ∞ (fun p : S × F₁ => coneGate k c η p.1 p.2) q := by
  have : Fact (Module.finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hn0 : ‖q.2‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have h₂ : ContDiffAt ℝ ∞ (fun v : F₁ => ‖‖v‖⁻¹ • v - e₀‖ ^ 2) q.2 :=
    ((((contDiffAt_norm ℝ h0).inv hn0).smul contDiffAt_id).sub contDiffAt_const).norm_sq ℝ
  have hd : ContMDiffAt (tubeModel (k + 1) k) 𝓘(ℝ, ℝ) ∞
      (fun p : S × F₁ => ‖‖p.2‖⁻¹ • p.2 - e₀‖ ^ 2) q :=
    h₂.contMDiffAt.comp q contMDiff_snd.contMDiffAt
  have ha : ContMDiffAt (tubeModel (k + 1) k) 𝓘(ℝ, F₁) ∞ (fun p : S × F₁ => (p.1 : F₁)) q :=
    ((contMDiff_coe_sphere (m := ∞) (n := k) (E := F₁)).comp contMDiff_fst).contMDiffAt
  have h₁ : ContDiff ℝ ∞ (fun x : F₁ => ‖x - (c : F₁)‖ ^ 2) :=
    (contDiff_id.sub contDiff_const).norm_sq ℝ
  have he : ContMDiffAt (tubeModel (k + 1) k) 𝓘(ℝ, ℝ) ∞
      (fun p : S × F₁ => ‖(p.1 : F₁) - c‖ ^ 2) q :=
    h₁.contDiffAt.comp_contMDiffAt ha
  have hz : ContDiff ℝ ∞ (fun x : ℝ => Real.smoothTransition ((1 - x / η ^ 2) * (4 / 3))) :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_id.div_const _)).mul contDiff_const)
  exact hz.contDiffAt.comp_contMDiffAt (he.add hd)

theorem contMDiffAt_coneScale (c : S) {η : ℝ} (hη : 0 < η) {q : S × F₁} (h0 : q.2 ≠ 0) :
    ContMDiffAt (tubeModel (k + 1) k) 𝓘(ℝ, ℝ) ∞
      (fun p : S × F₁ => coneCap (coneRadius k c η p.1 p.2) η ‖p.2‖ / ‖p.2‖) q := by
  have hn0 : ‖q.2‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hn : ContMDiffAt (tubeModel (k + 1) k) 𝓘(ℝ, ℝ) ∞ (fun p : S × F₁ => ‖p.2‖) q :=
    (contDiffAt_norm ℝ h0).contMDiffAt.comp q contMDiff_snd.contMDiffAt
  have hg := contMDiffAt_coneGate k c η h0
  have hR : ContMDiffAt (tubeModel (k + 1) k) 𝓘(ℝ, ℝ) ∞
      (fun p : S × F₁ => coneRadius k c η p.1 p.2 - η / 2) q := by
    have h : ContDiff ℝ ∞ (fun x : ℝ => η + 2 * x - η / 2) :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).sub contDiff_const
    exact h.contDiffAt.comp_contMDiffAt hg
  have h₈ : (η / 8 : ℝ) ≠ 0 := by positivity
  have hu : ContMDiffAt (tubeModel (k + 1) k) 𝓘(ℝ, ℝ) ∞
      (fun p : S × F₁ => (‖p.2‖ - (coneRadius k c η p.1 p.2 - η / 2)) / (η / 8)) q :=
    (hn.sub hR).div₀ contMDiffAt_const h₈
  have hf : ContMDiffAt (tubeModel (k + 1) k) 𝓘(ℝ, ℝ) ∞
      (fun p : S × F₁ =>
        fibreRadius ((‖p.2‖ - (coneRadius k c η p.1 p.2 - η / 2)) / (η / 8))) q :=
    contDiff_fibreRadius.contDiffAt.comp_contMDiffAt hu
  have ht : ContMDiffAt (tubeModel (k + 1) k) 𝓘(ℝ, ℝ) ∞
      (fun p : S × F₁ => coneCap (coneRadius k c η p.1 p.2) η ‖p.2‖) q :=
    hR.add (contMDiffAt_const.mul hf)
  exact ht.div₀ hn hn0

theorem contMDiff_coneSqueeze_snd {c : S} {η : ℝ} (hη : 0 < η) :
    ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ, F₁) ∞
      fun q : S × F₁ => coneScale k c η q.1 q.2 • q.2 := by
  intro q
  by_cases hq : ‖q.2‖ < 5 * η / 8
  · have hnear : ∀ᶠ p : S × F₁ in 𝓝 q, ‖p.2‖ < 5 * η / 8 :=
      continuous_snd.norm.continuousAt.eventually_lt_const hq
    refine contMDiff_snd.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hnear] with p hp
    rw [coneScale_of_norm_le k hη hp.le, one_smul]
  have hq' : η / 2 < ‖q.2‖ := lt_of_lt_of_le (by linarith) (not_lt.1 hq)
  have h0 : q.2 ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) hq')
  refine ((contMDiffAt_coneScale k c hη h0).smul
    contMDiff_snd.contMDiffAt).congr_of_eventuallyEq ?_
  have hnear : ∀ᶠ p : S × F₁ in 𝓝 q, η / 2 < ‖p.2‖ :=
    continuous_snd.norm.continuousAt.eventually_const_lt hq'
  filter_upwards [hnear] with p hp
  rw [coneScale, ite_eq_right (not_le.2 hp)]
  rfl

theorem injective_fderiv_coneFibre {c : S} {η : ℝ} (hη : 0 < η) (a : S) (w : F₁) :
    Injective (fderiv ℝ (fun v => coneScale k c η a v • v) w) := by
  by_cases hq : ‖w‖ < 5 * η / 8
  · have h : (fun v => coneScale k c η a v • v) =ᶠ[𝓝 w] id := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hq] with v hv
      change coneScale k c η a v • v = v
      rw [coneScale_of_norm_le k hη hv.le, one_smul]
    rw [h.fderiv_eq, fderiv_id]
    exact injective_id
  have hq' : η / 2 < ‖w‖ := lt_of_lt_of_le (by linarith) (not_lt.1 hq)
  have h0 : w ≠ 0 := norm_pos_iff.1 (lt_trans (by positivity) hq')
  have hn0 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
  set R := coneRadius k c η a w with hR
  set g : F₁ → ℝ := fun v => coneCap (coneRadius k c η a v) η ‖v‖ / ‖v‖ with hg
  have he : (fun v => coneScale k c η a v • v) =ᶠ[𝓝 w] fun v => g v • v := by
    filter_upwards [continuous_norm.continuousAt.eventually_const_lt hq'] with v hv
    rw [coneScale, ite_eq_right (not_le.2 hv)]
  rw [he.fderiv_eq]
  have hgd : HasFDerivAt g (fderiv ℝ g w) w :=
    ((contDiffAt_coneScale_fibre k c η a h0).differentiableAt (by simp)).hasFDerivAt
  have hf : HasFDerivAt (fun v => g v • v)
      (g w • ContinuousLinearMap.id ℝ F₁ + (fderiv ℝ g w).smulRight w) w :=
    hgd.smul (hasFDerivAt_id w)
  rw [hf.fderiv]
  have hgpos : 0 < g w := by
    have h := coneScale_pos k (c := c) hη a w
    rwa [coneScale, ite_eq_right (not_le.2 hq')] at h
  have hsp : 0 < fibreSpeed ((‖w‖ - (R - η / 2)) / (η / 8)) := fibreSpeed_pos _
  have hcap : HasDerivAt (coneCap R η) (fibreSpeed ((‖w‖ - (R - η / 2)) / (η / 8))) ‖w‖ := by
    have h₁ : HasDerivAt (fun s => (s - (R - η / 2)) / (η / 8)) (1 / (η / 8)) ‖w‖ :=
      ((hasDerivAt_id ‖w‖).sub_const _).div_const _
    have h₂ := (((hasDerivAt_fibreRadius _).comp ‖w‖ h₁).const_mul (η / 8)).const_add (R - η / 2)
    have e : η / 8 * (fibreSpeed ((‖w‖ - (R - η / 2)) / (η / 8)) * (1 / (η / 8))) =
        fibreSpeed ((‖w‖ - (R - η / 2)) / (η / 8)) := by
      field_simp
    rw [e] at h₂
    exact h₂
  have hrad : (g w • ContinuousLinearMap.id ℝ F₁ + (fderiv ℝ g w).smulRight w) w =
      (fibreSpeed ((‖w‖ - (R - η / 2)) / (η / 8))) • w := by
    have hl : HasDerivAt (fun t : ℝ => (1 + t) • w) ((1 : ℝ) • w) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const w
    have hf' : HasFDerivAt (fun v => g v • v)
        (g w • ContinuousLinearMap.id ℝ F₁ + (fderiv ℝ g w).smulRight w)
        ((fun t : ℝ => (1 + t) • w) 0) := by
      have e : (fun t : ℝ => (1 + t) • w) 0 = w := by
        change (1 + 0 : ℝ) • w = w
        rw [add_zero, one_smul]
      rw [e]
      exact hf
    have h₁ := hf'.comp_hasDerivAt (0 : ℝ) hl
    rw [one_smul] at h₁
    have hn : HasDerivAt (fun t : ℝ => (1 + t) * ‖w‖) ‖w‖ 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const ‖w‖
      rwa [one_mul] at h
    have hcap' : HasDerivAt (coneCap R η) (fibreSpeed ((‖w‖ - (R - η / 2)) / (η / 8)))
        ((1 + 0) * ‖w‖) := by
      rwa [add_zero, one_mul]
    have h₂ := ((hcap'.comp (0 : ℝ) hn).div_const ‖w‖).smul_const w
    have e₂ : fibreSpeed ((‖w‖ - (R - η / 2)) / (η / 8)) * ‖w‖ / ‖w‖ =
        fibreSpeed ((‖w‖ - (R - η / 2)) / (η / 8)) := mul_div_cancel_right₀ _ hn0
    rw [e₂] at h₂
    refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
    have ht' : 0 < 1 + t := by linarith [show (-1 : ℝ) < t from ht]
    have hnt : ‖(1 + t) • w‖ = (1 + t) * ‖w‖ := by rw [norm_smul, Real.norm_of_nonneg ht'.le]
    have hdir : ‖(1 + t) • w‖⁻¹ • ((1 + t) • w) = ‖w‖⁻¹ • w := by
      rw [hnt, smul_smul, mul_inv, mul_comm (1 + t)⁻¹, mul_assoc, inv_mul_cancel₀ ht'.ne',
        mul_one]
    have hRt : coneRadius k c η a ((1 + t) • w) = R := by
      rw [hR]
      unfold coneRadius coneGate
      rw [hdir]
    change g ((1 + t) • w) • ((1 + t) • w) =
      (coneCap R η ((1 + t) * ‖w‖) / ‖w‖) • w
    have hgt : g ((1 + t) • w) = coneCap R η ((1 + t) * ‖w‖) / ((1 + t) * ‖w‖) := by
      change coneCap (coneRadius k c η a ((1 + t) • w)) η ‖(1 + t) • w‖ / ‖(1 + t) • w‖ = _
      rw [hRt, hnt]
    rw [hgt, smul_smul]
    congr 1
    field_simp
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hx' : g w • x + (fderiv ℝ g w x) • w = 0 := hx
  have hxw : x = (-(fderiv ℝ g w x) / g w) • w := by
    have h : g w • x = -(fderiv ℝ g w x) • w := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hx'
    have h' := congrArg (fun y => (g w)⁻¹ • y) h
    simp only [smul_smul, inv_mul_cancel₀ hgpos.ne', one_smul] at h'
    rw [div_eq_inv_mul]
    exact h'
  set κ := -(fderiv ℝ g w x) / g w with hκ
  rw [hxw, map_smul, hrad, smul_smul] at hx
  have h := (smul_eq_zero.1 hx).resolve_right h0
  rw [hxw, (mul_eq_zero.1 h).resolve_right hsp.ne', zero_smul]

theorem isLocalDiffeomorph_coneSqueeze {c : S} {η : ℝ} (hη : 0 < η) :
    IsLocalDiffeomorph (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ (coneSqueeze k c η) :=
  fun q => isLocalDiffeomorphAt_sphereFibre k isOpen_univ (mem_univ q)
    (contMDiff_coneSqueeze_snd k hη).contMDiffOn (injective_fderiv_coneFibre k hη q.1 q.2)

theorem coneSqueeze_of_norm_le {c : S} {η : ℝ} (hη : 0 < η) {q : S × F₁}
    (hq : ‖q.2‖ ≤ 5 * η / 8) : coneSqueeze k c η q = q :=
  Prod.ext rfl (by
    change coneScale k c η q.1 q.2 • q.2 = q.2
    rw [coneScale_of_norm_le k hη hq, one_smul])

theorem coneSqueeze_of_near {c : S} {η : ℝ} (hη : 0 < η) {q : S × F₁}
    (hq : ‖(q.1 : F₁) - c‖ ^ 2 + ‖‖q.2‖⁻¹ • q.2 - e₀‖ ^ 2 ≤ η ^ 2 / 4)
    (hn : ‖q.2‖ ≤ 2 + 5 * η / 8) : coneSqueeze k c η q = q := by
  have hg : coneGate k c η q.1 q.2 = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    have h : (‖(q.1 : F₁) - c‖ ^ 2 + ‖‖q.2‖⁻¹ • q.2 - e₀‖ ^ 2) / η ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hR : coneRadius k c η q.1 q.2 = η + 2 := by rw [coneRadius, hg, mul_one]
  refine Prod.ext rfl ?_
  change coneScale k c η q.1 q.2 • q.2 = q.2
  rw [coneScale_of_le k hη (by rw [hR]; linarith), one_smul]

theorem coneSqueeze_thin {c : S} {η : ℝ} (hη : 0 < η) {q : S × F₁}
    (h : η ≤ ‖(coneSqueeze k c η q).2‖) :
    ‖((coneSqueeze k c η q).1 : F₁) - c‖ ≤ η ∧
      ‖‖(coneSqueeze k c η q).2‖⁻¹ • (coneSqueeze k c η q).2 - e₀‖ ≤ η := by
  change η ≤ ‖coneScale k c η q.1 q.2 • q.2‖ at h
  change ‖(q.1 : F₁) - c‖ ≤ η ∧
    ‖‖coneScale k c η q.1 q.2 • q.2‖⁻¹ • (coneScale k c η q.1 q.2 • q.2) - e₀‖ ≤ η
  rw [coneDirection k hη]
  have hlt := h.trans_lt (norm_coneScale_smul_lt k hη q.1 q.2)
  have hg : coneGate k c η q.1 q.2 ≠ 0 := fun hg => by
    rw [coneRadius, hg, mul_zero, add_zero] at hlt
    exact lt_irrefl _ hlt
  have hz : (‖(q.1 : F₁) - c‖ ^ 2 + ‖‖q.2‖⁻¹ • q.2 - e₀‖ ^ 2) / η ^ 2 < 1 := by
    by_contra hc
    exact hg (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 hc]))
  rw [div_lt_one (by positivity)] at hz
  constructor
  · exact (sq_le_sq₀ (norm_nonneg _) hη.le).1
      (by linarith [sq_nonneg ‖‖q.2‖⁻¹ • q.2 - e₀‖])
  · exact (sq_le_sq₀ (norm_nonneg _) hη.le).1
      (by linarith [sq_nonneg ‖(q.1 : F₁) - c‖])

theorem norm_coneSqueeze_lt {c : S} {η : ℝ} (hη : 0 < η) (q : S × F₁) :
    ‖(coneSqueeze k c η q).2‖ < η + 2 :=
  (norm_coneScale_smul_lt k hη q.1 q.2).trans_le (coneRadius_le k c η q.1 q.2)

theorem coneSqueeze_limit {c : S} {η : ℕ → ℝ} (hη : ∀ n, 0 < η n)
    (h0 : Tendsto η atTop (𝓝 0)) {q : ℕ → S × F₁} {s : S × F₁}
    (hs : Tendsto (fun n => coneSqueeze k c (η n) (q n)) atTop (𝓝 s)) :
    s.2 = 0 ∨ s.1 = c ∧ ∃ t ∈ Icc (0 : ℝ) 2, s.2 = t • e₀ := by
  by_cases hs0 : s.2 = 0
  · exact Or.inl hs0
  refine Or.inr ?_
  have hs2 : Tendsto (fun n => (coneSqueeze k c (η n) (q n)).2) atTop (𝓝 s.2) :=
    (continuous_snd.tendsto s).comp hs
  have hn := hs2.norm
  have hpos : 0 < ‖s.2‖ := norm_pos_iff.2 hs0
  have hev : ∀ᶠ n in atTop, η n ≤ ‖(coneSqueeze k c (η n) (q n)).2‖ := by
    filter_upwards [h0.eventually_lt_const (half_pos hpos),
      hn.eventually_const_lt (half_lt_self hpos)] with n h₁ h₂
    exact (h₁.trans h₂).le
  have ha : Tendsto (fun n => ((coneSqueeze k c (η n) (q n)).1 : F₁)) atTop (𝓝 (s.1 : F₁)) :=
    (continuous_subtype_val.tendsto _).comp ((continuous_fst.tendsto s).comp hs)
  have hac : (s.1 : F₁) = c := by
    have h : Tendsto (fun n => ‖((coneSqueeze k c (η n) (q n)).1 : F₁) - c‖) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (hev.mono fun n hn => (coneSqueeze_thin k (hη n) hn).1) h0
    have h' := tendsto_nhds_unique (ha.sub_const (c : F₁)).norm h
    exact sub_eq_zero.1 (norm_eq_zero.1 h')
  have hd : ‖s.2‖⁻¹ • s.2 = e₀ := by
    have h : Tendsto (fun n => ‖‖(coneSqueeze k c (η n) (q n)).2‖⁻¹ •
        (coneSqueeze k c (η n) (q n)).2 - e₀‖) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (hev.mono fun n hn => (coneSqueeze_thin k (hη n) hn).2) h0
    have h' := tendsto_nhds_unique (((hn.inv₀ hpos.ne').smul hs2).sub_const e₀).norm h
    exact sub_eq_zero.1 (norm_eq_zero.1 h')
  have h2 : ‖s.2‖ ≤ 2 := by
    have h := le_of_tendsto_of_tendsto' hn (h0.add_const 2)
      fun n => (norm_coneSqueeze_lt k (hη n) (q n)).le
    rwa [zero_add] at h
  refine ⟨Subtype.ext hac, ‖s.2‖, ⟨hpos.le, h2⟩, ?_⟩
  rw [← hd, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

end Novikov.WallSurgery.Odd
