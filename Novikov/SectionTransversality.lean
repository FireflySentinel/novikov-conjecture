module

public import OAI.Analysis.Sard.CriticalValues
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

open Set MeasureTheory Function
open scoped ContDiff Topology

namespace Novikov

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem ae_regular_projectionSection (μ : Measure V) [μ.IsAddHaarMeasure]
    (U : Set E) (hU : IsOpen U) (P : E → V →L[ℝ] V) (w : E → V)
    (hP : ContDiffOn ℝ ∞ P U) (hw : ContDiffOn ℝ ∞ w U) (hPP : ∀ x ∈ U, (P x).comp (P x) = P x) :
    ∀ᵐ s ∂μ, ∀ x ∈ U, P x (w x + s) = 0 →
      ∀ y, P x y = y → ∃ h, fderiv ℝ (fun z => P z (w z + s)) x h = y := by
  let Φ : E × V → V := fun p => p.2 - P p.1 p.2 - w p.1
  have hΦ : ∀ p ∈ U ×ˢ (univ : Set V), ContDiffAt ℝ ∞ Φ p := by
    intro p hp
    have hPp : ContDiffAt ℝ ∞ (fun q : E × V => P q.1) p :=
      (hP.contDiffAt (hU.mem_nhds hp.1)).comp p contDiffAt_fst
    have hwp : ContDiffAt ℝ ∞ (fun q : E × V => w q.1) p :=
      (hw.contDiffAt (hU.mem_nhds hp.1)).comp p contDiffAt_fst
    exact (contDiffAt_snd.sub (hPp.clm_apply contDiffAt_snd)).sub hwp
  have hnull := OAI.Analysis.Sard.measure_criticalValues μ Φ (U ×ˢ univ) (hU.prod isOpen_univ) hΦ
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with s hs x hx hzero y hy
  let t := w x + s
  have hΦt : Φ (x, t) = s := by
    change t - P x t - w x = s
    rw [show P x t = 0 from hzero, sub_zero]
    exact add_sub_cancel_left (w x) s
  have hsurj : Surjective (fderiv ℝ Φ (x, t)) := by
    by_contra h
    exact hs ⟨(x, t), ⟨⟨hx, mem_univ _⟩, h⟩, hΦt⟩
  let A := fderiv ℝ P x
  let B := fderiv ℝ w x
  have hPx : HasFDerivAt P A x := ((hP.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hwx : HasFDerivAt w B x := ((hw.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hfst : HasFDerivAt (Prod.fst : E × V → E) (ContinuousLinearMap.fst ℝ E V) (x, t) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (Prod.snd : E × V → V) (ContinuousLinearMap.snd ℝ E V) (x, t) := hasFDerivAt_snd
  have hDΦ : HasFDerivAt Φ (ContinuousLinearMap.snd ℝ E V -
      ((P x).comp (ContinuousLinearMap.snd ℝ E V) + (A.comp (ContinuousLinearMap.fst ℝ E V)).flip t) -
      B.comp (ContinuousLinearMap.fst ℝ E V)) (x, t) :=
    (hsnd.sub ((hPx.comp (x, t) hfst).clm_apply hsnd)).sub (hwx.comp (x, t) hfst)
  let F : E → V := fun z => P z (w z + s)
  have hF : HasFDerivAt F ((P x).comp B + A.flip t) x := hPx.clm_apply (hwx.add_const s)
  have hFP : F =ᶠ[𝓝 x] fun z => P z (F z) := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact (DFunLike.congr_fun (hPP z hz) (w z + s)).symm
  have hrange : (P x).comp B + A.flip t = (P x).comp ((P x).comp B + A.flip t) := by
    have h := (hPx.clm_apply hF).congr_of_eventuallyEq hFP
    have he := hF.unique h
    rwa [show F x = 0 from hzero, map_zero, add_zero] at he
  obtain ⟨⟨h, τ⟩, hτ⟩ := hsurj (-y)
  rw [hDΦ.fderiv] at hτ
  have hτ' : τ - (P x τ + A h t) - B h = -y := hτ
  have hidem (v : V) : P x (P x v) = P x v := DFunLike.congr_fun (hPP x hx) v
  have hy' : P x (B h) + P x (A h t) = y := by
    have h' := congrArg (P x) hτ'
    rw [map_sub, map_sub, map_add, map_neg, hidem, hy] at h'
    apply neg_injective
    rw [← h']
    abel
  refine ⟨h, ?_⟩
  change fderiv ℝ F x h = y
  rw [hF.fderiv]
  refine (DFunLike.congr_fun hrange h).trans ?_
  change P x (P x (B h) + A h t) = y
  rw [map_add, hidem]
  exact hy'

theorem ae_regular_weightedProjectionSection (μ : Measure V) [μ.IsAddHaarMeasure]
    (U : Set E) (hU : IsOpen U) (P : E → V →L[ℝ] V) (w : E → V) (ρ : E → ℝ)
    (hP : ContDiffOn ℝ ∞ P U) (hw : ContDiffOn ℝ ∞ w U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hρ0 : ∀ x ∈ U, 0 ≤ ρ x) (hPP : ∀ x ∈ U, (P x).comp (P x) = P x)
    (hreg : ∀ x ∈ U, ρ x = 0 → P x (w x) = 0 → ∀ y, P x y = y →
      ∃ h, fderiv ℝ (fun z => P z (w z)) x h = y) :
    ∀ᵐ s ∂μ, ∀ x ∈ U, P x (w x + ρ x • s) = 0 →
      ∀ y, P x y = y → ∃ h, fderiv ℝ (fun z => P z (w z + ρ z • s)) x h = y := by
  have hW : IsOpen (U ∩ ρ ⁻¹' {0}ᶜ) := hρ.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  filter_upwards [ae_regular_projectionSection μ (U ∩ ρ ⁻¹' {0}ᶜ) hW P (fun x => (ρ x)⁻¹ • w x)
    (hP.mono inter_subset_left)
    (((hρ.mono inter_subset_left).inv fun x hx => hx.2).smul (hw.mono inter_subset_left))
    (fun x hx => hPP x hx.1)] with s hs x hx hz y hy
  have hd (z : E) (hz : z ∈ U) : DifferentiableAt ℝ (fun z => P z (w z + ρ z • s)) z :=
    ((hP.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).clm_apply
      (((hw.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).add
        (((hρ.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).smul_const s))
  have hρd : DifferentiableAt ℝ ρ x := (hρ.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  by_cases h0 : ρ x = 0
  · have hmin : IsLocalMin ρ x := by
      filter_upwards [hU.mem_nhds hx] with z hz
      rw [h0]
      exact hρ0 z hz
    have hz' : P x (w x) = 0 := by simpa [h0] using hz
    obtain ⟨h, hh⟩ := hreg x hx h0 hz' y hy
    refine ⟨h, ?_⟩
    have hPd : DifferentiableAt ℝ P x := (hP.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hwd : DifferentiableAt ℝ w x := (hw.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have h₁ : HasFDerivAt (fun z => w z + ρ z • s) (fderiv ℝ w x) x := by
      have h := hwd.hasFDerivAt.add (hρd.hasFDerivAt.smul_const s)
      rwa [hmin.fderiv_eq_zero, ContinuousLinearMap.zero_smulRight, add_zero] at h
    have h₂ := (hPd.hasFDerivAt.clm_apply h₁).fderiv
    have h₃ := (hPd.hasFDerivAt.clm_apply hwd.hasFDerivAt).fderiv
    rw [h0, zero_smul, add_zero] at h₂
    rw [h₂, ← h₃]
    exact hh
  · have hxW : x ∈ U ∩ ρ ⁻¹' {0}ᶜ := ⟨hx, h0⟩
    have hscale (z : E) (hz : ρ z ≠ 0) : P z (w z + ρ z • s) = ρ z • P z ((ρ z)⁻¹ • w z + s) := by
      rw [← map_smul, smul_add, smul_inv_smul₀ hz]
    have hz' : P x ((ρ x)⁻¹ • w x + s) = 0 :=
      (smul_eq_zero.mp ((hscale x h0).symm.trans hz)).resolve_left h0
    obtain ⟨h, hh⟩ := hs x hxW hz' y hy
    refine ⟨(ρ x)⁻¹ • h, ?_⟩
    have hg : DifferentiableAt ℝ (fun z => P z ((ρ z)⁻¹ • w z + s)) x :=
      ((hP.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).clm_apply
        (((hρd.inv h0).smul ((hw.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))).add_const s)
    have he : (fun z => P z (w z + ρ z • s)) =ᶠ[𝓝 x]
        fun z => ρ z • P z ((ρ z)⁻¹ • w z + s) := by
      filter_upwards [hW.mem_nhds hxW] with z hz
      exact hscale z hz.2
    have h₄ : HasFDerivAt (fun z => ρ z • P z ((ρ z)⁻¹ • w z + s))
        (ρ x • fderiv ℝ (fun z => P z ((ρ z)⁻¹ • w z + s)) x +
          (fderiv ℝ ρ x).smulRight (P x ((ρ x)⁻¹ • w x + s))) x :=
      hρd.hasFDerivAt.smul hg.hasFDerivAt
    rw [he.fderiv_eq, h₄.fderiv]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, hz',
      smul_zero, add_zero]
    change ρ x • fderiv ℝ (fun z => P z ((ρ z)⁻¹ • w z + s)) x ((ρ x)⁻¹ • h) = y
    rw [map_smul, smul_inv_smul₀ h0]
    exact hh

end Novikov
