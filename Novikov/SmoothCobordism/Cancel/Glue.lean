module

public import Novikov.SmoothCobordism.Cancel.Model
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Cancel

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem nonempty_straightening_of_charts (ξ : f.GradientLikeField) (p q : c.total) (l m : ℕ)
    {U : Set c.total} (hU : IsOpen U)
    (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v) (hvneg : ∀ s, s < 0 ∨ 1 < s → v s < 0)
    (F : Model l m → ℝ) (hF : Continuous F)
    {c₁ τ e r : ℝ} (he : 0 < e) (heτ : 2 * e ≤ τ) (hr : 0 < r)
    (G Gi : Model l m → Model l m) (hGi : ContDiff ℝ ∞ Gi)
    (hG : ContDiffOn ℝ ∞ G (Ioo (-e) (τ + e) ×ˢ ball 0 r))
    (hGiG : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball 0 r, Gi (G z) = z)
    (hFG : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball 0 r, F (G z) = c₁ + z.1)
    (cf : Model l m → ℝ) (hcf : ContDiff ℝ ∞ cf)
    (hcfpos : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball 0 r, 0 < cf (G z))
    (hGd : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball 0 r,
      HasDerivAt (fun t => G (t, z.2)) (cf (G z) • modelField v (G z)) z.1)
    (H : Model l m → c.total)
    (hH : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ H
      (Ioo (-e) (τ + e) ×ˢ ball 0 r))
    (hHinj : InjOn H (Ioo (-e) (τ + e) ×ˢ ball 0 r))
    (hHinv : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball 0 r,
      (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) H z).IsInvertible)
    (hfH : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball 0 r, f (H z) = c₁ + z.1)
    (lam : c.total → ℝ) (hlam : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ lam)
    (hlampos : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball 0 r, 0 < lam (H z))
    (hHd : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball 0 r,
      HasMFDerivAt 𝓘(ℝ) (cobordismModel (k + 1)) (fun t => H (t, z.2)) z.1
        ((1 : ℝ →L[ℝ] ℝ).smulRight (lam (H z) • ξ.toFun (H z))))
    (gp gr : Model l m → c.total) {Op Or' : Set (Model l m)} (hOp : IsOpen Op) (hOr : IsOpen Or')
    (hgp : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gp Op)
    (hgr : ContMDiffOn 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) ∞ gr Or')
    (hgpinj : InjOn gp Op) (hgrinj : InjOn gr Or')
    (hgpinv : ∀ u ∈ Op,
      (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gp u).IsInvertible)
    (hgrinv : ∀ u ∈ Or',
      (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gr u).IsInvertible)
    (hfgp : ∀ u ∈ Op, f (gp u) = F u) (hfgr : ∀ u ∈ Or', f (gr u) = F u)
    (hgpfield : ∀ u ∈ Op, F u < c₁ + e →
      mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gp u (modelField v u) = ξ.toFun (gp u))
    (hgrfield : ∀ u ∈ Or', c₁ + τ - e < F u →
      mfderiv 𝓘(ℝ, Model l m) (cobordismModel (k + 1)) gr u (modelField v u) = ξ.toFun (gr u))
    (hpG : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball 0 r, z.1 < e → G z ∈ Op ∧ H z = gp (G z))
    (hrG : ∀ z ∈ Ioo (-e) (τ + e) ×ˢ ball 0 r, τ - e < z.1 → G z ∈ Or' ∧ H z = gr (G z))
    (h0 : (0 : Model l m) ∈ Op) (hF0 : F 0 ≤ c₁) (hgp0 : gp 0 = p)
    (h1 : ((1, 0) : Model l m) ∈ Or') (hF1 : c₁ + τ ≤ F (1, 0)) (hgr1 : gr (1, 0) = q)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, (((s, 0) : Model l m) ∈ Op ∧ F (s, 0) ≤ c₁) ∨
      (((s, 0) : Model l m) ∈ Or' ∧ c₁ + τ ≤ F (s, 0)) ∨ ∃ t ∈ Icc 0 τ, G (t, 0) = (s, 0))
    (hGseg : ∀ t ∈ Icc (0 : ℝ) τ, G (t, 0) ∈ segment l m)
    (htr : ξ.trajectory p q =
      gp '' {u | u ∈ segment l m ∧ u ∈ Op ∧ F u ≤ c₁} ∪
      (fun t : ℝ => H (t, 0)) '' Icc 0 τ ∪
      gr '' {u | u ∈ segment l m ∧ u ∈ Or' ∧ c₁ + τ ≤ F u})
    (htrU : ξ.trajectory p q ⊆ U) :
    Nonempty (Straightening ξ p q l m U) := by
  classical
  set I := cobordismModel (k + 1) with hI
  set B0 : Set (Model l m) := Ioo (-e) (τ + e) ×ˢ ball 0 r with hB0
  have hB0o : IsOpen B0 := isOpen_Ioo.prod isOpen_ball
  have dG : ∀ z ∈ B0, HasFDerivAt G (fderiv ℝ G z) z := fun z hz =>
    ((hG.contDiffAt (hB0o.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have dGi : ∀ u, HasFDerivAt Gi (fderiv ℝ Gi u) u := fun u =>
    (hGi.differentiable (by simp) u).hasFDerivAt
  have inv : ∀ z ∈ B0, ∀ w, fderiv ℝ Gi (G z) (fderiv ℝ G z w) = w := by
    intro z hz w
    have h2 : HasFDerivAt (Gi ∘ G) (ContinuousLinearMap.id ℝ (Model l m)) z :=
      (hasFDerivAt_id z).congr_of_eventuallyEq (by
        filter_upwards [hB0o.mem_nhds hz] with y hy using hGiG y hy)
    exact DFunLike.congr_fun (((dGi (G z)).comp z (dG z hz)).unique h2) w
  have eqv : ∀ z ∈ B0, ∃ A : Model l m ≃L[ℝ] Model l m,
      (A : Model l m →L[ℝ] Model l m) = fderiv ℝ G z ∧
      (A.symm : Model l m →L[ℝ] Model l m) = fderiv ℝ Gi (G z) := by
    intro z hz
    have hi : Injective (fderiv ℝ G z).toLinearMap := fun a b hab => by
      have h := congrArg (fderiv ℝ Gi (G z)) (show fderiv ℝ G z a = fderiv ℝ G z b from hab)
      rwa [inv z hz, inv z hz] at h
    set A := (LinearEquiv.ofInjectiveEndo _ hi).toContinuousLinearEquiv with hA
    have hAv : ∀ w, A w = fderiv ℝ G z w := fun _ => rfl
    refine ⟨A, ContinuousLinearMap.ext hAv, ContinuousLinearMap.ext fun w => ?_⟩
    have h := inv z hz (A.symm w)
    rw [← hAv, A.apply_symm_apply] at h
    exact h.symm
  set C : Set (Model l m) := G '' B0 with hC
  have hCo : IsOpen C := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨A, hA, -⟩ := eqv z hz
    have hs : HasStrictFDerivAt G (A : Model l m →L[ℝ] Model l m) z :=
      (hG.contDiffAt (hB0o.mem_nhds hz)).hasStrictFDerivAt' (hA ▸ dG z hz) (by simp)
    rw [← hs.map_nhds_eq_of_equiv]
    exact image_mem_map (hB0o.mem_nhds hz)
  have hCG : ∀ u ∈ C, Gi u ∈ B0 ∧ G (Gi u) = u := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hGiG z hz]
    exact ⟨hz, rfl⟩
  set Φ : Model l m → c.total := fun u =>
    if u ∈ C then H (Gi u) else if F u < c₁ + τ / 2 then gp u else gr u with hΦ
  set A : Set (Model l m) := Op ∩ F ⁻¹' Iio (c₁ + e) with hA
  set Bd : Set (Model l m) := Or' ∩ F ⁻¹' Ioi (c₁ + τ - e) with hBd
  have hAo : IsOpen A := hOp.inter (isOpen_Iio.preimage hF)
  have hBo : IsOpen Bd := hOr.inter (isOpen_Ioi.preimage hF)
  have ΦC : ∀ u ∈ C, Φ u = H (Gi u) := fun u hu => ite_eq_left hu
  have ΦG : ∀ z ∈ B0, Φ (G z) = H z := fun z hz => by
    rw [ΦC _ (mem_image_of_mem _ hz), hGiG z hz]
  have CA : ∀ u ∈ C, F u < c₁ + e → u ∈ A ∧ H (Gi u) = gp u := by
    rintro _ ⟨z, hz, rfl⟩ h
    have hz1 : z.1 < e := by
      have := hFG z hz
      linarith
    obtain ⟨a1, a2⟩ := hpG z hz hz1
    exact ⟨⟨a1, h⟩, by rw [hGiG z hz, a2]⟩
  have CB : ∀ u ∈ C, c₁ + τ - e < F u → u ∈ Bd ∧ H (Gi u) = gr u := by
    rintro _ ⟨z, hz, rfl⟩ h
    have hz1 : τ - e < z.1 := by
      have := hFG z hz
      linarith
    obtain ⟨a1, a2⟩ := hrG z hz hz1
    exact ⟨⟨a1, h⟩, by rw [hGiG z hz, a2]⟩
  have ΦA : ∀ u ∈ A, Φ u = gp u := by
    intro u hu
    by_cases h : u ∈ C
    · rw [ΦC u h, (CA u h hu.2).2]
    · have h' : F u < c₁ + τ / 2 := by
        have : F u < c₁ + e := hu.2
        linarith
      exact (ite_eq_right h).trans (ite_eq_left h')
  have ΦB : ∀ u ∈ Bd, Φ u = gr u := by
    intro u hu
    by_cases h : u ∈ C
    · rw [ΦC u h, (CB u h hu.2).2]
    · have h' : ¬F u < c₁ + τ / 2 := by
        have : c₁ + τ - e < F u := hu.2
        intro
        linarith
      exact (ite_eq_right h).trans (ite_eq_right h')
  set D : Set (Model l m) := A ∪ C ∪ Bd with hD
  have hDo : IsOpen D := (hAo.union hCo).union hBo
  have fΦ : ∀ u ∈ D, f (Φ u) = F u := by
    rintro u ((h | h) | h)
    · rw [ΦA u h, hfgp u h.1]
    · obtain ⟨a1, a2⟩ := hCG u h
      rw [ΦC u h, hfH _ a1, ← hFG _ a1, a2]
    · rw [ΦB u h, hfgr u h.1]
  have DA : ∀ u ∈ D, F u < c₁ + e → u ∈ A := by
    rintro u ((h | h) | h) hu
    · exact h
    · exact (CA u h hu).1
    · have : c₁ + τ - e < F u := h.2
      linarith
  have DB : ∀ u ∈ D, c₁ + τ - e < F u → u ∈ Bd := by
    rintro u ((h | h) | h) hu
    · have : F u < c₁ + e := h.2
      linarith
    · exact (CB u h hu).1
    · exact h
  have DC : ∀ u ∈ D, c₁ + e ≤ F u → F u ≤ c₁ + τ - e → u ∈ C := by
    rintro u ((h | h) | h) h₁ h₂
    · exact absurd h.2 (not_lt.mpr h₁)
    · exact h
    · exact absurd h.2 (not_lt.mpr h₂)
  have Φinj : InjOn Φ D := by
    intro u hu u' hu' h
    have hFu : F u = F u' := by rw [← fΦ u hu, ← fΦ u' hu', h]
    rcases lt_or_ge (F u) (c₁ + e) with h₁ | h₁
    · have a := DA u hu h₁
      have a' := DA u' hu' (hFu ▸ h₁)
      rw [ΦA u a, ΦA u' a'] at h
      exact hgpinj a.1 a'.1 h
    rcases lt_or_ge (c₁ + τ - e) (F u) with h₂ | h₂
    · have a := DB u hu h₂
      have a' := DB u' hu' (hFu ▸ h₂)
      rw [ΦB u a, ΦB u' a'] at h
      exact hgrinj a.1 a'.1 h
    · have a := DC u hu h₁ h₂
      have a' := DC u' hu' (hFu ▸ h₁) (hFu ▸ h₂)
      rw [ΦC u a, ΦC u' a'] at h
      have h' := hHinj (hCG u a).1 (hCG u' a').1 h
      rw [← (hCG u a).2, ← (hCG u' a').2, h']
  have eA : ∀ u ∈ A, Φ =ᶠ[𝓝 u] gp := fun u hu => by
    filter_upwards [hAo.mem_nhds hu] with y hy using ΦA y hy
  have eB : ∀ u ∈ Bd, Φ =ᶠ[𝓝 u] gr := fun u hu => by
    filter_upwards [hBo.mem_nhds hu] with y hy using ΦB y hy
  have eC : ∀ u ∈ C, Φ =ᶠ[𝓝 u] H ∘ Gi := fun u hu => by
    filter_upwards [hCo.mem_nhds hu] with y hy using ΦC y hy
  have hHat : ∀ u ∈ C, ContMDiffAt 𝓘(ℝ, Model l m) I ∞ (H ∘ Gi) u := fun u hu =>
    (hH.contMDiffAt (hB0o.mem_nhds (hCG u hu).1)).comp u hGi.contMDiff.contMDiffAt
  have Φs : ContMDiffOn 𝓘(ℝ, Model l m) I ∞ Φ D := by
    intro u hu
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases hu with (h | h) | h
    · exact (hgp.contMDiffAt (hOp.mem_nhds h.1)).congr_of_eventuallyEq (eA u h)
    · exact (hHat u h).congr_of_eventuallyEq (eC u h)
    · exact (hgr.contMDiffAt (hOr.mem_nhds h.1)).congr_of_eventuallyEq (eB u h)
  have dC : ∀ u ∈ C, HasMFDerivAt 𝓘(ℝ, Model l m) I Φ u
      ((mfderiv 𝓘(ℝ, Model l m) I H (Gi u)).comp (fderiv ℝ Gi u)) := by
    intro u hu
    have h₁ : MDifferentiableAt 𝓘(ℝ, Model l m) I H (Gi u) :=
      (hH.contMDiffAt (hB0o.mem_nhds (hCG u hu).1)).mdifferentiableAt (by simp)
    exact (h₁.hasMFDerivAt.comp u (dGi u).hasMFDerivAt).congr_of_eventuallyEq (eC u hu)
  have Hone : ∀ z ∈ B0, (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) I H z) ((1, 0) : Model l m) = lam (H z) • ξ.toFun (H z) := by
    intro z hz
    have h₁ : MDifferentiableAt 𝓘(ℝ, Model l m) I H z :=
      (hH.contMDiffAt (hB0o.mem_nhds hz)).mdifferentiableAt (by simp)
    have h₂ : HasFDerivAt (fun t : ℝ => ((t, z.2) : Model l m))
        (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) z.1 :=
      hasFDerivAt_prodMk_left z.1 z.2
    have h₃ := (show HasMFDerivAt 𝓘(ℝ, Model l m) I H (z.1, z.2)
      (mfderiv 𝓘(ℝ, Model l m) I H z) from h₁.hasMFDerivAt).comp z.1 h₂.hasMFDerivAt
    have h₄ := hasMFDerivAt_unique (f := H ∘ fun t : ℝ => ((t, z.2) : Model l m)) h₃ (hHd z hz)
    have h₅ := DFunLike.congr_fun h₄ (1 : ℝ)
    exact h₅.trans (one_smul ℝ _)
  have Gone : ∀ z ∈ B0, fderiv ℝ G z ((1, 0) : Model l m) = cf (G z) • modelField v (G z) := by
    intro z hz
    have h₂ : HasFDerivAt (fun t : ℝ => ((t, z.2) : Model l m))
        (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin m))) z.1 :=
      hasFDerivAt_prodMk_left z.1 z.2
    have h₃ := (show HasFDerivAt G (fderiv ℝ G z) (z.1, z.2) from dG z hz).comp z.1 h₂
    exact h₃.hasDerivAt.unique (hGd z hz)
  set fac : Model l m → ℝ := fun u => if u ∈ C then lam (Φ u) / cf u else 1 with hfac
  have fieldC : ∀ u ∈ C, mfderiv 𝓘(ℝ, Model l m) I Φ u (modelField v u) =
      (lam (Φ u) / cf u) • ξ.toFun (Φ u) := by
    intro u hu
    obtain ⟨hz, hGz⟩ := hCG u hu
    have hcu : 0 < cf u := by
      have := hcfpos _ hz
      rwa [hGz] at this
    have e₁ : fderiv ℝ Gi u (modelField v u) = (cf u)⁻¹ • ((1, 0) : Model l m) := by
      have h := inv _ hz ((1, 0) : Model l m)
      rw [Gone _ hz, hGz, map_smul] at h
      rw [← h, smul_smul, inv_mul_cancel₀ hcu.ne', one_smul]
    rw [(dC u hu).mfderiv, ΦC u hu]
    change (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) I H (Gi u)) (fderiv ℝ Gi u (modelField v u)) = _
    rw [e₁]
    have e₂ : (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          mfderiv 𝓘(ℝ, Model l m) I H (Gi u)) ((cf u)⁻¹ • ((1, 0) : Model l m)) =
        (lam (H (Gi u)) / cf u) • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
          ξ.toFun (H (Gi u))) := by
      rw [map_smul, Hone _ hz]
      exact (smul_smul _ _ _).trans (by rw [mul_comm, ← div_eq_mul_inv])
    exact e₂
  have ξne : ∀ u ∈ C, ξ.toFun (Φ u) ≠ 0 := by
    intro u hu h
    obtain ⟨hz, -⟩ := hCG u hu
    rw [ΦC u hu] at h
    have h₁ := Hone _ hz
    rw [h] at h₁
    obtain ⟨E, hE⟩ := hHinv _ hz
    rw [← hE] at h₁
    have h₂ : E ((1, 0) : Model l m) = 0 := h₁.trans (by
      change lam (H (Gi u)) • (0 : TangentSpace I (H (Gi u))) = 0
      exact smul_zero _)
    exact one_ne_zero (congrArg Prod.fst (E.injective (h₂.trans (map_zero E).symm)))
  have field : ∀ u ∈ D, mfderiv 𝓘(ℝ, Model l m) I Φ u (modelField v u) = fac u • ξ.toFun (Φ u) := by
    intro u hu
    by_cases hc : u ∈ C
    · rw [fieldC u hc, show fac u = lam (Φ u) / cf u from ite_eq_left hc]
    rw [show fac u = 1 from ite_eq_right hc, one_smul]
    rcases hu with (h | h) | h
    · rw [(eA u h).mfderiv_eq, ΦA u h]
      exact hgpfield u h.1 h.2
    · exact absurd h hc
    · rw [(eB u h).mfderiv_eq, ΦB u h]
      exact hgrfield u h.1 h.2
  have facone : ∀ u ∈ A ∪ Bd, fac u = 1 := by
    intro u hu
    by_cases hc : u ∈ C
    swap
    · exact ite_eq_right hc
    have h₁ : mfderiv 𝓘(ℝ, Model l m) I Φ u (modelField v u) = ξ.toFun (Φ u) := by
      rcases hu with h | h
      · rw [(eA u h).mfderiv_eq, ΦA u h]
        exact hgpfield u h.1 h.2
      · rw [(eB u h).mfderiv_eq, ΦB u h]
        exact hgrfield u h.1 h.2
    have h₂ := field u (Or.inl (Or.inr hc))
    rw [h₁] at h₂
    have h₃ : (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ξ.toFun (Φ u)) =
        fac u • (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from ξ.toFun (Φ u)) := h₂
    exact smul_left_injective ℝ (show (show (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      ξ.toFun (Φ u)) ≠ 0 from ξne u hc) (h₃.symm.trans (one_smul ℝ _).symm)
  have facpos : ∀ u ∈ D, 0 < fac u := by
    intro u hu
    by_cases hc : u ∈ C
    swap
    · rw [show fac u = 1 from ite_eq_right hc]
      exact one_pos
    obtain ⟨hz, hGz⟩ := hCG u hc
    have hcu : 0 < cf u := by
      have := hcfpos _ hz
      rwa [hGz] at this
    rw [show fac u = lam (Φ u) / cf u from ite_eq_left hc, ΦC u hc]
    exact div_pos (hlampos _ hz) hcu
  have facs : ContDiffOn ℝ ∞ fac D := by
    intro u hu
    refine ContDiffAt.contDiffWithinAt ?_
    have onAB : u ∈ A ∪ Bd → ContDiffAt ℝ ∞ fac u := fun h => by
      refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hAo.union hBo).mem_nhds h] with y hy using facone y hy
    rcases hu with (h | h) | h
    · exact onAB (Or.inl h)
    swap
    · exact onAB (Or.inr h)
    have h₁ : ContDiffAt ℝ ∞ (fun y => lam (H (Gi y)) / cf y) u := by
      refine (contMDiffAt_iff_contDiffAt.mp (hlam.contMDiffAt.comp u (hHat u h))).div
        hcf.contDiffAt ?_
      obtain ⟨hz, hGz⟩ := hCG u h
      have := hcfpos _ hz
      rw [hGz] at this
      exact this.ne'
    refine h₁.congr_of_eventuallyEq ?_
    filter_upwards [hCo.mem_nhds h] with y hy
    rw [show fac y = lam (Φ y) / cf y from ite_eq_left hy, ΦC y hy]
  have Φinv : ∀ u ∈ D, (show Model l m →L[ℝ] (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv 𝓘(ℝ, Model l m) I Φ u).IsInvertible := by
    rintro u ((h | h) | h)
    · rw [(eA u h).mfderiv_eq]
      exact hgpinv u h.1
    · obtain ⟨hz, hGz⟩ := hCG u h
      rw [(dC u h).mfderiv]
      obtain ⟨A', -, hA'⟩ := eqv _ hz
      rw [hGz] at hA'
      exact (hHinv _ hz).comp
        (show (fderiv ℝ Gi u).IsInvertible from ⟨A'.symm, hA'⟩)
    · rw [(eB u h).mfderiv_eq]
      exact hgrinv u h.1
  have B0mem : ∀ t ∈ Icc (0 : ℝ) τ, ((t, 0) : Model l m) ∈ B0 := fun t ht =>
    ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_ball_self hr⟩
  have pA : ∀ u ∈ Op, F u ≤ c₁ → u ∈ A := fun u hu h => ⟨hu, show F u < c₁ + e by linarith⟩
  have qB : ∀ u ∈ Or', c₁ + τ ≤ F u → u ∈ Bd :=
    fun u hu h => ⟨hu, show c₁ + τ - e < F u by linarith⟩
  have segD : segment l m ⊆ D := by
    rintro _ ⟨s, hs, rfl⟩
    rcases hseg s hs with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨t, ht, a⟩
    · exact Or.inl (Or.inl (pA _ a1 a2))
    · exact Or.inr (qB _ a1 a2)
    · exact Or.inl (Or.inr ⟨(t, 0), B0mem t ht, a⟩)
  have himg : Φ '' segment l m = ξ.trajectory p q := by
    rw [htr]
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      have hsg : ((s, 0) : Model l m) ∈ segment l m := ⟨s, hs, rfl⟩
      rcases hseg s hs with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨t, ht, a⟩
      · exact Or.inl (Or.inl ⟨_, ⟨hsg, a1, a2⟩, (ΦA _ (pA _ a1 a2)).symm⟩)
      · exact Or.inr ⟨_, ⟨hsg, a1, a2⟩, (ΦB _ (qB _ a1 a2)).symm⟩
      · refine Or.inl (Or.inr ⟨t, ht, ?_⟩)
        change H (t, 0) = Φ (s, 0)
        rw [← a, ΦG _ (B0mem t ht)]
    · rintro y ((⟨u, ⟨hus, huO, huF⟩, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨u, ⟨hus, huO, huF⟩, rfl⟩)
      · exact ⟨u, hus, ΦA _ (pA _ huO huF)⟩
      · exact ⟨G (t, 0), hGseg t ht, ΦG _ (B0mem t ht)⟩
      · exact ⟨u, hus, ΦB _ (qB _ huO huF)⟩
  have domo : IsOpen (D ∩ Φ ⁻¹' U) := Φs.continuousOn.isOpen_inter_preimage hDo hU
  have segdom : segment l m ⊆ D ∩ Φ ⁻¹' U := fun u hu =>
    ⟨segD hu, htrU (himg ▸ mem_image_of_mem Φ hu)⟩
  exact ⟨{
    speed := v
    contDiff_speed := hv
    speed_neg := hvneg
    domain := D ∩ Φ ⁻¹' U
    isOpen_domain := domo
    segment_subset := segdom
    toFun := Φ
    contMDiffOn := Φs.mono inter_subset_left
    factor := fac
    contDiffOn_factor := facs.mono inter_subset_left
    factor_pos := fun u hu => facpos u hu.1
    injOn := Φinj.mono inter_subset_left
    isInvertible := fun u hu => Φinv u hu.1
    field := fun u hu => field u hu.1
    apply_zero := (ΦA _ (pA _ h0 hF0)).trans hgp0
    apply_one := (ΦB _ (qB _ h1 hF1)).trans hgr1
    trajectory_eq := himg.symm
    mapsTo := fun u hu => hu.2 }⟩

end Novikov.SmoothCobordism.Cancel
