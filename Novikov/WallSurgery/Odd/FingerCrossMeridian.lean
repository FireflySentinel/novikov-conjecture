module

public import Novikov.WallSurgery.Odd.FingerSpheres

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover deckAction)
open scoped RealInnerProductSpace Classical

local notation "I" => unitInterval

namespace Novikov.WallSurgery.Odd

universe u v

section Setting

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z} {f H G : ι → FramedTube U P.map k}
  {i j : ι} {a : π} {ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
  {m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)} {r σ κ : ℝ}
  {x1 z1 : EuclideanSpace ℝ (Fin k)} {e' : EuclideanSpace ℝ (Fin k)}

variable (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e')
  (E : IsFingerTubes P f H G i j a ℓ m σ κ x1 z1)

include D E

theorem notMem_coreUnion_fingerTubes {y : S}
    (hy : y ∉ germBall (k := k) true x1 (σ * squash (3 / 2))) {w : F₁} (hw : w ≠ 0)
    (hwκ : ‖w‖ ≤ κ) : (H j (y, w)).1.1 ∉ coreUnion G := by
  intro h
  obtain ⟨l, s, hs⟩ := mem_iUnion.1 h
  change (G l (s, 0)).1.1 = (H j (y, w)).1.1 at hs
  have hH : (H j (y, w)).1.1 ∉ coreUnion H := D.straight.notMem_coreUnion j y hw
  by_cases hl : l = j ∧ s ∈ germBall (k := k) true x1 (σ * squash 2)
  · obtain ⟨rfl, hs2⟩ := hl
    obtain ⟨x, -, -, hx⟩ := core_inner D E hs2
    rw [hx] at hs
    by_cases h1 : ‖x‖ ≤ 1
    · refine D.param.outer y w hwκ hy ⟨(x, fingerHeight x, 0), ⟨h1, ?_, ?_⟩, hs⟩
      · change |fingerHeight x - fingerHeight x| ≤ 1 / 4
        rw [sub_self, abs_zero]
        norm_num
      · change ‖(0 : F₂)‖ ≤ 1 / 4
        rw [norm_zero]
        norm_num
    · rw [fingerHeight_eq_zero (le_of_not_ge h1)] at hs
      have h2 := core_planeX D.germ D.offset (v := (x, 0, 0)) ⟨rfl, rfl⟩
      exact hH (mem_iUnion.2 ⟨_, _, h2.trans hs⟩)
  · rw [core_far D E l s fun h h' => hl ⟨h, h'⟩] at hs
    exact hH (mem_iUnion.2 ⟨l, s, hs⟩)

omit E in
theorem notMem_germBall_of_lastCoord_nonpos {y : S} (h : lastCoord k (y : F₁) ≤ 0) :
    y ∉ germBall (k := k) true x1 (σ * squash (3 / 2)) := by
  rintro ⟨hd, hn⟩
  set x := (capCoord (d := k) (m := k) true (y, (0 : F₁))).1 with hx
  have e : capSphere' true x = y := capSphere_capCoord hd
  have h1 : ‖x‖ < 1 := by
    have h2 := norm_le_norm_sub_add x x1
    have h3 := mul_le_of_le_one_right D.offset.σpos.le (squash_lt_one' (3 / 2)).le
    linarith [D.offset.x1lt]
  have h4 : lastCoord k (y : F₁) = -((1 ^ 2 * ‖x‖ ^ 2 - 1) / (1 + 1 ^ 2 * ‖x‖ ^ 2)) := by
    rw [← e]
    change lastCoord k (capSign k true (stereo k 1 x)) = _
    rw [lastCoord_capSign_true, lastCoord_stereo]
  have h5 : (1 ^ 2 * ‖x‖ ^ 2 - 1) / (1 + 1 ^ 2 * ‖x‖ ^ 2) < 0 := by
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    nlinarith [norm_nonneg x]
  linarith

theorem sphereImage_crossSection_eq
    (e : C(crossRegion e', Cover U (offMap P.map (coreUnion G))))
    (he : ∀ v, coverForget (coreUnion G) (e v) = sheetZ f i ℓ σ x1 z1 v.1) :
    (sphereImage (e.comp (crossSection m e' D.unit)) :
        Homology ℤ (Cover U (offMap P.map (coreUnion G))) k) =
      Homology.map ℤ (coverRestrict (U := U) (φ := P.map) (coreUnion_subset_fingerCut D E)) k
        (deckAction U (offMap P.map (fingerCut f H i ℓ σ x1 z1)) k a
          (sphereImage (coverAvoid (fingerCut f H i ℓ σ x1 z1) (meridianSheet H κ j)
            (meridianSheet_notMem D j)))) := by
  have hσ := D.offset.σpos
  have hκ := D.param.κpos
  have hL : 0 < fingerLam κ := fingerLam_pos D
  have hLκ : fingerLam κ ≤ κ := fingerLam_le D
  have hu : ∀ s : S, ‖(s : F₁)‖ = 1 := fun s => mem_sphere_zero_iff_norm.1 s.2
  have hms : ∀ s : S, m s ≠ 0 := fun s h =>
    ne_zero_of_mem_unit_sphere s ((map_eq_zero_iff m m.injective).1 h)
  set vv : ℝ → S → V := fun c s => ((20 : ℝ) • e', (c • m s).1, (c • m s).2) with hvv
  have h20 : fingerHeight ((20 : ℝ) • e') = 0 :=
    fingerHeight_eq_zero (by rw [norm_smul, D.unit, mul_one]; norm_num)
  have hmem : ∀ c : ℝ, 0 < c → ∀ s : S, vv c s ∈ crossRegion e' := by
    intro c hc s
    refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
    · change 0 < ⟪e', (20 : ℝ) • e'⟫
      rw [inner_smul_right, real_inner_self_eq_norm_sq, D.unit]
      norm_num
    · change (c • m s).1 = fingerHeight ((20 : ℝ) • e') at h1
      change (c • m s).2 = 0 at h2
      rw [h20] at h1
      have h3 : c • m s = 0 := Prod.ext h1 h2
      exact hms s ((smul_eq_zero.1 h3).resolve_left hc.ne')
  have hvvc : Continuous fun p : ℝ × S => vv p.1 p.2 := by
    have h : Continuous fun p : ℝ × S => p.1 • m (p.2 : F₁) :=
      continuous_fst.smul (m.continuous.comp (continuous_subtype_val.comp continuous_snd))
    have h0 : Continuous fun _ : ℝ × S => (20 : ℝ) • e' := continuous_const
    exact h0.prodMk ((continuous_fst.comp h).prodMk (continuous_snd.comp h))
  set sh : ℝ × S → V := fun p => chartShift σ x1 z1 (vv p.1 p.2) with hsh
  have hshc : Continuous sh := (contDiff_chartShift σ x1 z1).continuous.comp hvvc
  set Wf : ℝ × S → F₁ := fun p => m.symm ((sh p).2.1, (sh p).2.2) with hWf
  have hWfc : Continuous Wf := m.symm.continuous.comp
    ((continuous_fst.comp (continuous_snd.comp hshc)).prodMk
      (continuous_snd.comp (continuous_snd.comp hshc)))
  set Tf : ℝ × S → ℝ := fun p => |(sh p).2.1| / 3 * ‖x1‖ with hTf
  have hTfc : Continuous Tf :=
    (((continuous_fst.comp (continuous_snd.comp hshc)).abs).div_const 3).mul continuous_const
  have hgap : 0 < σ * (squash 20 - squash (3 / 2)) :=
    mul_pos hσ (sub_pos.2 (strictMono_squash (by norm_num)))
  have h0sh : ∀ s : S, (sh (0, s)).2.1 = 0 ∧ (sh (0, s)).2.2 = 0 := by
    intro s
    have h1 : (vv 0 s).2.1 = 0 := by
      change ((0 : ℝ) • m s).1 = 0
      rw [zero_smul, Prod.fst_zero]
    have h2 : (vv 0 s).2.2 = 0 := by
      change ((0 : ℝ) • m s).2 = 0
      rw [zero_smul, Prod.snd_zero]
    constructor
    · change fingerTime (vv 0 s).2.1 = 0
      rw [h1, fingerTime_zero]
    · change σ • ballSquash (vv 0 s).2.2 + (fingerTime (vv 0 s).2.1 / 3) • z1 = 0
      rw [h1, h2, fingerTime_zero, zero_div, zero_smul, add_zero, ballSquash, smul_zero,
        smul_zero]
  have hev : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ s ∈ (univ : Set S),
      ‖Wf (c, s)‖ < κ ∧ Tf (c, s) < σ * (squash 20 - squash (3 / 2)) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
    have h1 : ‖Wf (0, s)‖ < κ := by
      change ‖m.symm ((sh (0, s)).2.1, (sh (0, s)).2.2)‖ < κ
      rw [(h0sh s).1, (h0sh s).2, Prod.mk_zero_zero, map_zero, norm_zero]
      exact hκ
    have h2 : Tf (0, s) < σ * (squash 20 - squash (3 / 2)) := by
      change |(sh (0, s)).2.1| / 3 * ‖x1‖ < _
      rw [(h0sh s).1, abs_zero, zero_div, zero_mul]
      exact hgap
    exact (hWfc.norm.continuousAt.eventually_lt_const h1).and
      (hTfc.continuousAt.eventually_lt_const h2)
  obtain ⟨lam, hlam, hlam0⟩ : ∃ lam : ℝ, (∀ s ∈ (univ : Set S), ‖Wf (lam, s)‖ < κ ∧
      Tf (lam, s) < σ * (squash 20 - squash (3 / 2))) ∧ 0 < lam :=
    ((hev.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  set X : S → F₂ := fun s => (sh (lam, s)).1 with hX
  set W : S → F₁ := fun s => Wf (lam, s) with hW
  have hXc : Continuous X :=
    continuous_fst.comp (hshc.comp (continuous_const.prodMk continuous_id))
  have hWc : Continuous W := hWfc.comp (continuous_const.prodMk continuous_id)
  have hXr : ∀ s, ‖X s‖ < r := by
    intro s
    have hT := fingerTime_mem (vv lam s).2.1
    have h1 : ‖σ • ballSquash ((20 : ℝ) • e')‖ ≤ σ := by
      rw [norm_smul, Real.norm_of_nonneg hσ.le]
      exact mul_le_of_le_one_right hσ.le (norm_ballSquash_lt_one _).le
    have h2 : ‖(1 - fingerTime (vv lam s).2.1 / 3) • x1‖ ≤ 2 * ‖x1‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (norm_nonneg _)
      · linarith [hT.2]
      · linarith [hT.1]
    change ‖σ • ballSquash ((20 : ℝ) • e') + (1 - fingerTime (vv lam s).2.1 / 3) • x1‖ < r
    linarith [norm_add_le (σ • ballSquash ((20 : ℝ) • e'))
      ((1 - fingerTime (vv lam s).2.1 / 3) • x1), D.offset.x1r2]
  have hXfar : ∀ s, σ * squash (3 / 2) ≤ ‖X s - x1‖ := by
    intro s
    have h1 : X s - x1 = σ • ballSquash ((20 : ℝ) • e') -
        (fingerTime (vv lam s).2.1 / 3) • x1 := by
      change σ • ballSquash ((20 : ℝ) • e') + (1 - fingerTime (vv lam s).2.1 / 3) • x1 - x1 = _
      module
    have h2 : ‖σ • ballSquash ((20 : ℝ) • e')‖ = σ * squash 20 := by
      rw [norm_smul, Real.norm_of_nonneg hσ.le, norm_ballSquash, norm_smul, D.unit, mul_one,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 20)]
    have h3 : ‖(fingerTime (vv lam s).2.1 / 3) • x1‖ = Tf (lam, s) := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (three_pos : (0 : ℝ) < 3)]
      rfl
    have h4 := norm_sub_norm_le (σ • ballSquash ((20 : ℝ) • e'))
      ((fingerTime (vv lam s).2.1 / 3) • x1)
    rw [← h1, h2, h3] at h4
    linarith [(hlam s (mem_univ s)).2]
  have hgerm : ∀ s, sheetZ f i ℓ σ x1 z1 (vv lam s) = a • H j (capSphere' true (X s), W s) := by
    intro s
    have h := D.germ.germ (X s) (W s) (hXr s) ((hlam s (mem_univ s)).1.trans D.param.κr)
    have hm : m (W s) = ((sh (lam, s)).2.1, (sh (lam, s)).2.2) := m.apply_symm_apply _
    rw [h, smul_inv_smul, hm]
    rfl
  let C : Set P.manifold := coreUnion G
  have hZ : ∀ v ∈ crossRegion e', (sheetZ f i ℓ σ x1 z1 v).1.1 ∈ Cᶜ := by
    intro v hv
    have h1 : (e ⟨v, hv⟩).1.1.1 = (sheetZ f i ℓ σ x1 z1 v).1.1 :=
      congrArg (fun y : Cover U P.map => y.1.1) (he ⟨v, hv⟩)
    exact h1 ▸ (e ⟨v, hv⟩).1.1.2
  have hom : ∀ (g0 g1 : C(S, Cover U (offMap P.map C))) (F : I × S → Cover U P.map),
      Continuous F → (∀ p, (F p).1.1 ∈ Cᶜ) → (∀ s, F (0, s) = coverForget C (g0 s)) →
      (∀ s, F (1, s) = coverForget C (g1 s)) → g0.Homotopic g1 := by
    intro g0 g1 F hF hav h0 h1
    refine ⟨{ toContinuousMap := coverAvoid C ⟨F, hF⟩ hav
              map_zero_left := fun s => ?_
              map_one_left := fun s => ?_ }⟩
    · exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun y : Cover U P.map => y.1.1) (h0 s)))
        (congrArg (fun y : Cover U P.map => y.1.2) (h0 s)))
    · exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun y : Cover U P.map => y.1.1) (h1 s)))
        (congrArg (fun y : Cover U P.map => y.1.2) (h1 s)))
  have hHj : ∀ (y : I × S → S) (w : I × S → F₁), Continuous y → Continuous w →
      Continuous fun p => a • H j (y p, w p) := fun y w hy hw =>
    (continuous_const_smul a).comp ((H j).continuous.comp (hy.prodMk hw))
  have hav : ∀ (y : S) (w : F₁), y ∉ germBall (k := k) true x1 (σ * squash (3 / 2)) → w ≠ 0 →
      ‖w‖ ≤ κ → (a • H j (y, w)).1.1 ∈ Cᶜ := fun y w hy hw hwκ =>
    notMem_coreUnion_fingerTubes D E hy hw hwκ
  have hτ : Continuous fun p : I × S => (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
  have hs : Continuous fun p : I × S => (p.2 : F₁) := continuous_subtype_val.comp continuous_snd
  have hLs : ∀ s : S, fingerLam κ • (s : F₁) ≠ 0 ∧ ‖fingerLam κ • (s : F₁)‖ ≤ κ := by
    intro s
    refine ⟨smul_ne_zero hL.ne' (ne_zero_of_mem_unit_sphere s), ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hL.le, hu, mul_one]
    exact hLκ
  have hfar : ∀ s, capSphere' true (X s) ∉ germBall (k := k) true x1 (σ * squash (3 / 2)) := by
    intro s h
    have h1 := h.2
    rw [capCoord_fst_capSphere] at h1
    exact absurd (hXfar s) (not_le.2 h1)
  set wB : I × S → F₁ := fun p =>
    (1 - (p.1 : ℝ)) • W p.2 + (p.1 : ℝ) • (fingerLam κ • (p.2 : F₁)) with hwB
  have hwBne : ∀ p, wB p ≠ 0 ∧ ‖wB p‖ ≤ κ := by
    rintro ⟨τ, s⟩
    have h0 : (0 : ℝ) ≤ τ := τ.2.1
    have h1 : (τ : ℝ) ≤ 1 := τ.2.2
    constructor
    · intro h
      have hm := congrArg m h
      have hmW : m (W s) = ((sh (lam, s)).2.1, (sh (lam, s)).2.2) := m.apply_symm_apply _
      change m ((1 - (τ : ℝ)) • W s + (τ : ℝ) • (fingerLam κ • (s : F₁))) = m 0 at hm
      rw [map_add, map_smul, map_smul, map_smul, hmW, map_zero] at hm
      have hfst := congrArg Prod.fst hm
      have hsnd := congrArg Prod.snd hm
      change (1 - (τ : ℝ)) * fingerTime (lam * (m s).1) +
        (τ : ℝ) * (fingerLam κ * (m s).1) = 0 at hfst
      change (1 - (τ : ℝ)) • (σ • ballSquash (lam • (m s).2) +
          (fingerTime (lam * (m s).1) / 3) • z1) +
        (τ : ℝ) • (fingerLam κ • (m s).2) = 0 at hsnd
      have ht : (m s).1 = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have h2 : fingerTime (lam * (m s).1) < 0 :=
            fingerTime_zero ▸ strictMono_fingerTime (mul_neg_of_pos_of_neg hlam0 hneg)
          rcases eq_or_lt_of_le h0 with h3 | h3
          · rw [← h3, sub_zero, one_mul, zero_mul, add_zero] at hfst
            exact h2.ne hfst
          · have h4 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) h2.le
            have h5 := mul_neg_of_pos_of_neg h3 (mul_neg_of_pos_of_neg hL hneg)
            linarith
        · have h2 : 0 < fingerTime (lam * (m s).1) :=
            fingerTime_zero ▸ strictMono_fingerTime (mul_pos hlam0 hpos)
          rcases eq_or_lt_of_le h0 with h3 | h3
          · rw [← h3, sub_zero, one_mul, zero_mul, add_zero] at hfst
            exact h2.ne' hfst
          · have h4 := mul_nonneg (sub_nonneg.2 h1) h2.le
            have h5 := mul_pos h3 (mul_pos hL hpos)
            linarith
      rw [ht, mul_zero, fingerTime_zero, zero_div, zero_smul, add_zero, ballSquash,
        smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul] at hsnd
      have hz : (m s).2 = 0 := by
        refine (smul_eq_zero.1 hsnd).resolve_left (ne_of_gt ?_)
        have hq : 0 < (√(1 + ‖lam • (m s).2‖ ^ 2))⁻¹ := by positivity
        have h2 : 0 ≤ (1 - (τ : ℝ)) * σ * (√(1 + ‖lam • (m s).2‖ ^ 2))⁻¹ * lam :=
          mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.2 h1) hσ.le) hq.le) hlam0.le
        rcases eq_or_lt_of_le h0 with h3 | h3
        · rw [← h3, sub_zero, one_mul, zero_mul, add_zero]
          exact mul_pos (mul_pos hσ hq) hlam0
        · exact add_pos_of_nonneg_of_pos h2 (mul_pos h3 hL)
      exact hms s (Prod.ext ht hz)
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h1), Real.norm_of_nonneg h0]
      have h2 := mul_le_mul_of_nonneg_left (hlam s (mem_univ s)).1.le (sub_nonneg.2 h1)
      have h3 := mul_le_mul_of_nonneg_left (hLs s).2 h0
      change (1 - (τ : ℝ)) * ‖Wf (lam, s)‖ + _ ≤ κ
      linarith
  set n : S → F₂ := fun s => ‖X s - x1‖⁻¹ • (X s - x1) with hn
  have hd : ∀ s, 0 < ‖X s - x1‖ := fun s =>
    (mul_pos hσ (div_pos (by norm_num) (Real.sqrt_pos.2 (by norm_num)))).trans_le (hXfar s)
  have hnc : Continuous n :=
    ((hXc.sub continuous_const).norm.inv₀ fun s => (hd s).ne').smul (hXc.sub continuous_const)
  have hn1 : ∀ s, ‖n s‖ = 1 := fun s => norm_smul_inv_norm (norm_pos_iff.1 (hd s))
  set yC : I × S → F₂ := fun p =>
    x1 + ((1 - (p.1 : ℝ)) * ‖X p.2 - x1‖ + (p.1 : ℝ) * 2) • n p.2 with hyC
  have hyCc : Continuous yC := by
    have h : Continuous fun p : I × S => ‖X p.2 - x1‖ :=
      ((hXc.comp continuous_snd).sub continuous_const).norm
    exact continuous_const.add ((((continuous_const.sub hτ).mul h).add
      (hτ.mul continuous_const)).smul (hnc.comp continuous_snd))
  have hyCfar : ∀ p : I × S,
      capSphere' true (yC p) ∉ germBall (k := k) true x1 (σ * squash (3 / 2)) := by
    rintro ⟨τ, s⟩ h
    have h0 : (0 : ℝ) ≤ τ := τ.2.1
    have h1 : (τ : ℝ) ≤ 1 := τ.2.2
    have h2 := h.2
    rw [capCoord_fst_capSphere] at h2
    have h3 : σ * squash (3 / 2) ≤ 2 := by
      have := mul_le_of_le_one_right hσ.le (squash_lt_one' (3 / 2)).le
      linarith [D.param.σlt]
    have h4 : σ * squash (3 / 2) ≤ (1 - (τ : ℝ)) * ‖X s - x1‖ + (τ : ℝ) * 2 := by
      have h5 := mul_le_mul_of_nonneg_left (hXfar s) (sub_nonneg.2 h1)
      have h6 := mul_le_mul_of_nonneg_left h3 h0
      linarith
    have h7 : ‖yC (τ, s) - x1‖ = (1 - (τ : ℝ)) * ‖X s - x1‖ + (τ : ℝ) * 2 := by
      change ‖x1 + ((1 - (τ : ℝ)) * ‖X s - x1‖ + (τ : ℝ) * 2) • n s - x1‖ = _
      rw [add_sub_cancel_left, norm_smul, hn1, mul_one, Real.norm_of_nonneg
        (add_nonneg (mul_nonneg (sub_nonneg.2 h1) (hd s).le) (mul_nonneg h0 zero_le_two))]
    rw [h7] at h2
    exact absurd h4 (not_le.2 h2)
  set y1 : S → F₁ := fun s => (capSphere' true (x1 + (2 : ℝ) • n s) : F₁) with hy1
  have hy1c : Continuous y1 := continuous_subtype_val.comp
    ((contMDiff_capSphere' true).continuous.comp
      (continuous_const.add (hnc.const_smul (2 : ℝ))))
  have hy1l : ∀ s, lastCoord k (y1 s) ≤ 0 := by
    intro s
    have h1 : 1 ≤ ‖x1 + (2 : ℝ) • n s‖ := by
      have h2 : ‖(2 : ℝ) • n s‖ = 2 := by
        rw [norm_smul, hn1, mul_one, Real.norm_of_nonneg zero_le_two]
      have h3 := norm_sub_le (x1 + (2 : ℝ) • n s) x1
      rw [add_sub_cancel_left, h2] at h3
      linarith [D.offset.x1lt]
    change lastCoord k (capSign k true (stereo k 1 (x1 + (2 : ℝ) • n s))) ≤ 0
    rw [lastCoord_capSign_true, lastCoord_stereo, neg_nonpos]
    refine div_nonneg ?_ (by positivity)
    nlinarith [norm_nonneg (x1 + (2 : ℝ) • n s)]
  have hk : Fin.last k ≠ 0 := by
    intro h
    have h0 : k = 0 := congrArg Fin.val h
    subst h0
    have : e' = 0 := Subsingleton.elim _ _
    exact one_ne_zero (D.unit.symm.trans (by rw [this, norm_zero]))
  set p0 : F₁ := -EuclideanSpace.single (Fin.last k) 1 with hp0
  have hp0l : lastCoord k p0 = -1 := by rw [hp0, map_neg, lastCoord_single]
  have hbl : lastCoord k ((basePoint k).1 : F₁) = 0 := by
    change (EuclideanSpace.single 0 1 : F₁) (Fin.last k) = 0
    rw [PiLp.single_apply, ite_eq_right hk]
  have hp0n : ‖p0‖ = 1 := by rw [hp0, norm_neg, PiLp.norm_single, norm_one]
  set vD : I × S → F₁ := fun p => (1 - (p.1 : ℝ)) • y1 p.2 + (p.1 : ℝ) • p0 with hvD
  have hvDne : ∀ p, vD p ≠ 0 := by
    rintro ⟨τ, s⟩ h
    have h1 : (τ : ℝ) ≤ 1 := τ.2.2
    have h2 := congrArg (lastCoord k) h
    change lastCoord k ((1 - (τ : ℝ)) • y1 s + (τ : ℝ) • p0) = lastCoord k 0 at h2
    rw [map_add, map_smul, map_smul, map_zero, hp0l, smul_eq_mul, smul_eq_mul] at h2
    have h3 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h1) (hy1l s)
    have h4 : (τ : ℝ) = 0 := le_antisymm (by linarith) τ.2.1
    change (1 - (τ : ℝ)) • y1 s + (τ : ℝ) • p0 = 0 at h
    rw [h4, sub_zero, one_smul, zero_smul, add_zero] at h
    have h5 : ‖y1 s‖ = 1 := mem_sphere_zero_iff_norm.1 (capSphere' true (x1 + (2 : ℝ) • n s)).2
    rw [h, norm_zero] at h5
    exact zero_ne_one h5
  set vE : I × S → F₁ := fun p => (1 - (p.1 : ℝ)) • p0 + (p.1 : ℝ) • ((basePoint k).1 : F₁) with hvE
  have hvEne : ∀ p, vE p ≠ 0 := by
    rintro ⟨τ, s⟩ h
    have h2 := congrArg (lastCoord k) h
    change lastCoord k ((1 - (τ : ℝ)) • p0 + (τ : ℝ) • ((basePoint k).1 : F₁)) =
      lastCoord k 0 at h2
    rw [map_add, map_smul, map_smul, map_zero, hp0l, hbl, smul_zero, add_zero, smul_eq_mul] at h2
    have h4 : (τ : ℝ) = 1 := by linarith
    change (1 - (τ : ℝ)) • p0 + (τ : ℝ) • ((basePoint k).1 : F₁) = 0 at h
    rw [h4, sub_self, zero_smul, one_smul, zero_add] at h
    exact ne_zero_of_mem_unit_sphere (basePoint k) h
  have hvDc : Continuous vD :=
    ((continuous_const.sub hτ).smul (hy1c.comp continuous_snd)).add (hτ.smul continuous_const)
  have hvEc : Continuous vE :=
    ((continuous_const.sub hτ).smul continuous_const).add (hτ.smul continuous_const)
  have hDfar : ∀ p, unitVector (vD p) (hvDne p) ∉
      germBall (k := k) true x1 (σ * squash (3 / 2)) := by
    intro p
    refine notMem_germBall_of_lastCoord_nonpos D ?_
    change lastCoord k (‖vD p‖⁻¹ • vD p) ≤ 0
    rw [map_smul, smul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) ?_
    change lastCoord k ((1 - (p.1 : ℝ)) • y1 p.2 + (p.1 : ℝ) • p0) ≤ 0
    rw [map_add, map_smul, map_smul, hp0l, smul_eq_mul, smul_eq_mul]
    have h3 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 p.1.2.2) (hy1l p.2)
    linarith [p.1.2.1]
  have hEfar : ∀ p, unitVector (vE p) (hvEne p) ∉
      germBall (k := k) true x1 (σ * squash (3 / 2)) := by
    intro p
    refine notMem_germBall_of_lastCoord_nonpos D ?_
    change lastCoord k (‖vE p‖⁻¹ • vE p) ≤ 0
    rw [map_smul, smul_eq_mul]
    refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (norm_nonneg _)) ?_
    change lastCoord k ((1 - (p.1 : ℝ)) • p0 + (p.1 : ℝ) • ((basePoint k).1 : F₁)) ≤ 0
    rw [map_add, map_smul, map_smul, hp0l, hbl, smul_zero, add_zero, smul_eq_mul]
    linarith [p.1.2.2]
  set cA : I × S → ℝ := fun p => (1 - (p.1 : ℝ)) * crossScale m + (p.1 : ℝ) * lam with hcA
  have hcApos : ∀ p, 0 < cA p := by
    intro p
    rcases eq_or_lt_of_le p.1.2.1 with h | h
    · change 0 < (1 - (p.1 : ℝ)) * crossScale m + (p.1 : ℝ) * lam
      rw [← h, sub_zero, one_mul, zero_mul, add_zero]
      exact crossScale_pos m
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.2 p.1.2.2) (crossScale_pos m).le) (mul_pos h hlam0)
  set FA : I × S → Cover U P.map := fun p => sheetZ f i ℓ σ x1 z1 (vv (cA p) p.2) with hFA
  set FB : I × S → Cover U P.map := fun p => a • H j (capSphere' true (X p.2), wB p) with hFB
  set FC : I × S → Cover U P.map := fun p =>
    a • H j (capSphere' true (yC p), fingerLam κ • (p.2 : F₁)) with hFC
  set FD : I × S → Cover U P.map := fun p =>
    a • H j (unitVector (vD p) (hvDne p), fingerLam κ • (p.2 : F₁)) with hFD
  set FE : I × S → Cover U P.map := fun p =>
    a • H j (unitVector (vE p) (hvEne p), fingerLam κ • (p.2 : F₁)) with hFE
  have hFAc : Continuous FA := by
    have h : Continuous cA :=
      ((continuous_const.sub hτ).mul continuous_const).add (hτ.mul continuous_const)
    exact continuous_sheetZ.comp (hvvc.comp (h.prodMk continuous_snd))
  have hFBc : Continuous FB := hHj _ _
    ((contMDiff_capSphere' true).continuous.comp (hXc.comp continuous_snd))
    (((continuous_const.sub hτ).smul (hWc.comp continuous_snd)).add
      (hτ.smul (hs.const_smul (fingerLam κ))))
  have hFCc : Continuous FC := hHj _ _ ((contMDiff_capSphere' true).continuous.comp hyCc)
    (hs.const_smul (fingerLam κ))
  have hFDc : Continuous FD := hHj _ _ (continuous_unitVector hvDc hvDne)
    (hs.const_smul (fingerLam κ))
  have hFEc : Continuous FE := hHj _ _ (continuous_unitVector hvEc hvEne)
    (hs.const_smul (fingerLam κ))
  have hFAa : ∀ p, (FA p).1.1 ∈ Cᶜ := fun p => hZ _ (hmem _ (hcApos p) _)
  have hFBa : ∀ p, (FB p).1.1 ∈ Cᶜ := fun p => hav _ _ (hfar p.2) (hwBne p).1 (hwBne p).2
  have hFCa : ∀ p, (FC p).1.1 ∈ Cᶜ := fun p => hav _ _ (hyCfar p) (hLs p.2).1 (hLs p.2).2
  have hFDa : ∀ p, (FD p).1.1 ∈ Cᶜ := fun p => hav _ _ (hDfar p) (hLs p.2).1 (hLs p.2).2
  have hFEa : ∀ p, (FE p).1.1 ∈ Cᶜ := fun p => hav _ _ (hEfar p) (hLs p.2).1 (hLs p.2).2
  have h0c : ∀ {F : I × S → Cover U P.map}, Continuous F → Continuous fun s => F (0, s) :=
    fun hF => hF.comp (continuous_const.prodMk continuous_id)
  set gB : C(S, Cover U (offMap P.map C)) :=
    coverAvoid C ⟨fun s => FB (0, s), h0c hFBc⟩ (fun s => hFBa (0, s)) with hgB
  set gC : C(S, Cover U (offMap P.map C)) :=
    coverAvoid C ⟨fun s => FC (0, s), h0c hFCc⟩ (fun s => hFCa (0, s)) with hgC
  set gD : C(S, Cover U (offMap P.map C)) :=
    coverAvoid C ⟨fun s => FD (0, s), h0c hFDc⟩ (fun s => hFDa (0, s)) with hgD
  set gE : C(S, Cover U (offMap P.map C)) :=
    coverAvoid C ⟨fun s => FE (0, s), h0c hFEc⟩ (fun s => hFEa (0, s)) with hgE
  have hMa : ∀ s, (((Novikov.LefschetzDuality.translate π a : C(Cover U P.map, Cover U P.map)).comp
      (meridianSheet H κ j)) s).1.1 ∈ Cᶜ := fun s h =>
    meridianSheet_notMem D j s (coreUnion_subset_fingerCut D E h)
  set gF : C(S, Cover U (offMap P.map C)) :=
    coverAvoid C ((Novikov.LefschetzDuality.translate π a : C(Cover U P.map, Cover U P.map)).comp (meridianSheet H κ j))
      hMa with hgF
  have hA : (e.comp (crossSection m e' D.unit)).Homotopic gB := by
    refine hom _ _ FA hFAc hFAa (fun s => ?_) (fun s => ?_)
    · have h : cA (0, s) = crossScale m := by
        change (1 - (0 : ℝ)) * crossScale m + 0 * lam = _
        rw [sub_zero, one_mul, zero_mul, add_zero]
      change sheetZ f i ℓ σ x1 z1 (vv (cA (0, s)) s) = _
      rw [h]
      exact (he (crossSection m e' D.unit s)).symm
    · have h : cA (1, s) = lam := by
        change (1 - (1 : ℝ)) * crossScale m + 1 * lam = _
        rw [sub_self, zero_mul, zero_add, one_mul]
      have h' : wB (0, s) = W s := by
        change (1 - (0 : ℝ)) • W s + (0 : ℝ) • (fingerLam κ • (s : F₁)) = _
        rw [sub_zero, one_smul, zero_smul, add_zero]
      change sheetZ f i ℓ σ x1 z1 (vv (cA (1, s)) s) = a • H j (capSphere' true (X s), wB (0, s))
      rw [h, h', hgerm]
  have hB : gB.Homotopic gC := by
    refine hom _ _ FB hFBc hFBa (fun _ => rfl) (fun s => ?_)
    have h : wB (1, s) = fingerLam κ • (s : F₁) := by
      change (1 - (1 : ℝ)) • W s + (1 : ℝ) • (fingerLam κ • (s : F₁)) = _
      rw [sub_self, zero_smul, one_smul, zero_add]
    have h' : yC (0, s) = X s := by
      change x1 + ((1 - (0 : ℝ)) * ‖X s - x1‖ + 0 * 2) • n s = X s
      rw [sub_zero, one_mul, zero_mul, add_zero]
      change x1 + ‖X s - x1‖ • (‖X s - x1‖⁻¹ • (X s - x1)) = X s
      rw [smul_inv_smul₀ (hd s).ne', add_sub_cancel]
    change a • H j (capSphere' true (X s), wB (1, s)) =
      a • H j (capSphere' true (yC (0, s)), fingerLam κ • (s : F₁))
    rw [h, h']
  have hCD : gC.Homotopic gD := by
    refine hom _ _ FC hFCc hFCa (fun _ => rfl) (fun s => ?_)
    have h : yC (1, s) = x1 + (2 : ℝ) • n s := by
      change x1 + ((1 - (1 : ℝ)) * ‖X s - x1‖ + 1 * 2) • n s = _
      rw [sub_self, zero_mul, zero_add, one_mul]
    have h' : unitVector (vD (0, s)) (hvDne _) = capSphere' true (x1 + (2 : ℝ) • n s) := by
      have h1 : vD (0, s) = (1 : ℝ) • y1 s := by
        change (1 - (0 : ℝ)) • y1 s + (0 : ℝ) • p0 = _
        rw [sub_zero, zero_smul, add_zero]
      rw [unitVector_congr h1]
      exact unitVector_smul (capSphere' true (x1 + (2 : ℝ) • n s)) one_pos _
    change a • H j (capSphere' true (yC (1, s)), fingerLam κ • (s : F₁)) =
      a • H j (unitVector (vD (0, s)) (hvDne _), fingerLam κ • (s : F₁))
    rw [h, h']
  have hDE : gD.Homotopic gE := by
    refine hom _ _ FD hFDc hFDa (fun _ => rfl) (fun s => ?_)
    have h : vD (1, s) = vE (0, s) := by
      change (1 - (1 : ℝ)) • y1 s + (1 : ℝ) • p0 =
        (1 - (0 : ℝ)) • p0 + (0 : ℝ) • ((basePoint k).1 : F₁)
      rw [sub_self, zero_smul, one_smul, zero_add, sub_zero, one_smul, zero_smul, add_zero]
    change a • H j (unitVector (vD (1, s)) (hvDne _), fingerLam κ • (s : F₁)) =
      a • H j (unitVector (vE (0, s)) (hvEne _), fingerLam κ • (s : F₁))
    rw [unitVector_congr h]
  have hEF : gE.Homotopic gF := by
    refine hom _ _ FE hFEc hFEa (fun _ => rfl) (fun s => ?_)
    have h : unitVector (vE (1, s)) (hvEne _) = basePoint k := by
      have h1 : vE (1, s) = (1 : ℝ) • ((basePoint k).1 : F₁) := by
        change (1 - (1 : ℝ)) • p0 + (1 : ℝ) • ((basePoint k).1 : F₁) = _
        rw [sub_self, zero_smul, zero_add]
      rw [unitVector_congr h1]
      exact unitVector_smul (basePoint k) one_pos _
    change a • H j (unitVector (vE (1, s)) (hvEne _), fingerLam κ • (s : F₁)) =
      a • H j (basePoint k, capRadial κ 1 (s : F₁))
    rw [h, capRadial_one_unit κ (hu s)]
  have hall := (((hA.trans hB).trans hCD).trans hDE).trans hEF
  refine (DFunLike.congr_fun (Homology.map_eq_of_homotopic ℤ hall k) _).trans (Eq.symm ?_)
  refine (congrArg (Homology.map ℤ (coverRestrict (U := U) (φ := P.map)
    (coreUnion_subset_fingerCut D E)) k) (deck_sphereImage_coverAvoid (k := k)
      (fingerCut f H i ℓ σ x1 z1) a (meridianSheet H κ j) (meridianSheet_notMem D j))).trans ?_
  exact map_coverRestrict_sphereImage (coreUnion_subset_fingerCut D E) _ _

end Setting

end Novikov.WallSurgery.Odd
