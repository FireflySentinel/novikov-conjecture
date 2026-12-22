module

public import Novikov.WallSurgery.Odd.TrackPatch

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module MeasureTheory
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

theorem eventually_eq_imp_eq_of_injective_mfderiv {k n : ℕ} {P : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin k)) X] [IsManifold (𝓡 k) ∞ X] {Ω : Type*}
    [TopologicalSpace Ω] [ChartedSpace (Fin n → ℝ) Ω] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ Ω]
    (f : P × ℝ × X → Ω) (t₀ : ℝ) (a₀ : X)
    (hf : ContMDiffAt (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod (𝓡 k))) 𝓘(ℝ, Fin n → ℝ) ∞ f (0, t₀, a₀))
    (hd : Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin n → ℝ) (fun a => f (0, t₀, a)) a₀)) :
    ∀ᶠ y in 𝓝 ((0 : P), t₀, a₀, a₀),
      f (y.1, y.2.1, y.2.2.1) = f (y.1, y.2.1, y.2.2.2) → y.2.2.1 = y.2.2.2 := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set φ := extChartAt (𝓡 k) a₀ with hφ
  set c := extChartAt 𝓘(ℝ, Fin n → ℝ) (f (0, t₀, a₀)) with hc
  let h : P × ℝ × EuclideanSpace ℝ (Fin k) → Fin n → ℝ := fun y => c (f (y.1, y.2.1, φ.symm y.2.2))
  let Φ : P × ℝ × EuclideanSpace ℝ (Fin k) → P × ℝ × (Fin n → ℝ) := fun y => (y.1, y.2.1, h y)
  set y₀ : P × ℝ × EuclideanSpace ℝ (Fin k) := (0, t₀, φ a₀) with hy₀
  have hφa : φ.symm (φ a₀) = a₀ := extChartAt_to_inv a₀
  have hsymm : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ φ.symm (φ a₀) :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 k) (n := ∞) a₀).contMDiffAt
      ((isOpen_extChartAt_target a₀).mem_nhds (mem_extChartAt_target a₀))
  have hh : ContDiffAt ℝ ∞ h y₀ := by
    have hmap : ContMDiffAt 𝓘(ℝ, P × ℝ × EuclideanSpace ℝ (Fin k))
        (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod (𝓡 k))) ∞
        (fun y : P × ℝ × EuclideanSpace ℝ (Fin k) => (y.1, y.2.1, φ.symm y.2.2)) y₀ :=
      (contDiff_fst.contMDiff y₀).prodMk (((contDiff_fst.comp contDiff_snd).contMDiff y₀).prodMk
        (hsymm.comp y₀ ((contDiff_snd.comp contDiff_snd).contMDiff y₀)))
    have hval : (y₀.1, y₀.2.1, φ.symm y₀.2.2) = (0, t₀, a₀) := by
      change ((0 : P), t₀, φ.symm (φ a₀)) = _
      rw [hφa]
    have h₁ : ContMDiffAt 𝓘(ℝ, P × ℝ × EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, Fin n → ℝ) ∞ (fun y => f
        (y.1, y.2.1, φ.symm y.2.2)) y₀ :=
      (hval ▸ hf :).comp y₀ hmap
    have h₂ : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ c (f (y₀.1, y₀.2.1, φ.symm y₀.2.2)) :=
        by
      rw [hval]
      exact contMDiffAt_extChartAt
    have h₃ := h₂.comp y₀ h₁
    exact contMDiffAt_iff_contDiffAt.1 h₃
  have hΦ : ContDiffAt ℝ ∞ Φ y₀ :=
    contDiffAt_fst.prodMk ((contDiffAt_fst.comp y₀ contDiffAt_snd).prodMk hh)
  have hslice : Injective (fderiv ℝ (fun a => h (0, t₀, a)) (φ a₀)) := by
    set g : X → Ω := fun a => f (0, t₀, a) with hgdef
    have hg : MDifferentiableAt (𝓡 k) 𝓘(ℝ, Fin n → ℝ) g a₀ := by
      have h₁ : ContMDiffAt (𝓡 k) (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod (𝓡 k))) ∞
          (fun a : X => ((0 : P), t₀, a)) a₀ :=
        contMDiffAt_const.prodMk (contMDiffAt_const.prodMk contMDiffAt_id)
      exact (hf.comp a₀ h₁).mdifferentiableAt hne
    have e : (fun a => h (0, t₀, a)) = (c ∘ g) ∘ φ.symm := rfl
    have hsd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) φ.symm (φ a₀) :=
      hsymm.mdifferentiableAt hne
    have hcd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) c (g a₀) :=
      (contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt hne
    have hgd : MDifferentiableAt (𝓡 k) 𝓘(ℝ, Fin n → ℝ) g (φ.symm (φ a₀)) := by
      rw [hφa]
      exact hg
    have hcd' : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) c (g (φ.symm (φ a₀))) := by
      rw [hφa]
      exact hcd
    have m := mfderiv_comp (I' := 𝓡 k) (φ a₀) (g := c ∘ g) (f := φ.symm)
      (hcd'.comp (φ.symm (φ a₀)) hgd) hsd
    have m' := mfderiv_comp (I' := 𝓘(ℝ, Fin n → ℝ)) (φ.symm (φ a₀)) (g := c) (f := g) hcd' hgd
    have ef : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, Fin n → ℝ) ((c ∘ g) ∘ φ.symm)
        (φ a₀) = fderiv ℝ ((c ∘ g) ∘ φ.symm) (φ a₀) := mfderiv_eq_fderiv
    rw [e, ← ef, m, m']
    have i₁ : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) φ.symm (φ a₀)) := by
      have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 k)
        (mem_extChartAt_target a₀)
      rw [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ] at hinv
      exact hinv.bijective.injective
    have i₂ : Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin n → ℝ) g
        (φ.symm (φ a₀))) := by
      rw [hφa]
      exact hd
    have i₃ : Injective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) c
        (g (φ.symm (φ a₀)))) := by
      rw [hφa]
      exact (isInvertible_mfderiv_extChartAt (mem_extChartAt_source _)).bijective.injective
    exact (i₃.comp i₂).comp i₁
  have hinj : Injective (fderiv ℝ Φ y₀) := by
    have hD : HasFDerivAt Φ ((ContinuousLinearMap.fst ℝ P (ℝ × EuclideanSpace ℝ (Fin k))).prod
        (((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin k))).comp
          (ContinuousLinearMap.snd ℝ P _)).prod (fderiv ℝ h y₀))) y₀ :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp y₀ hasFDerivAt_snd).prodMk
        (hh.differentiableAt hne).hasFDerivAt)
    rw [hD.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
    obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
    change v.1 = 0 at h₁
    change v.2.1 = 0 at h₂
    change fderiv ℝ h y₀ v = 0 at h₃
    have ev : v = (0, 0, v.2.2) := Prod.ext h₁ (Prod.ext h₂ rfl)
    have hsl : HasFDerivAt (fun a => h (0, t₀, a))
        ((fderiv ℝ h y₀).comp ((ContinuousLinearMap.inr ℝ P _).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin k))))) (φ a₀) :=
      (hh.differentiableAt hne).hasFDerivAt.comp (φ a₀)
        ((hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : P) (t₀, φ a₀)).comp (φ a₀)
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) t₀ (φ a₀)))
    have h0 : v.2.2 = 0 := by
      refine (injective_iff_map_eq_zero _).1 hslice _ ?_
      rw [hsl.fderiv]
      change fderiv ℝ h y₀ (0, 0, v.2.2) = 0
      rw [← ev]
      exact h₃
    rw [ev, h0]
    rfl
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective
    (fderiv ℝ Φ y₀ : P × ℝ × EuclideanSpace ℝ (Fin k) →ₗ[ℝ] P × ℝ × (Fin n → ℝ))
    (LinearMap.ker_eq_bot.2 hinj)
  let Lc := LinearMap.toContinuousLinearMap L
  have hG : ContDiffAt ℝ ∞ (Lc ∘ Φ) y₀ := Lc.contDiff.contDiffAt.comp y₀ hΦ
  have hGd : HasFDerivAt (Lc ∘ Φ)
      (ContinuousLinearEquiv.refl ℝ (P × ℝ × EuclideanSpace ℝ (Fin k)) :
        P × ℝ × EuclideanSpace ℝ (Fin k) →L[ℝ] P × ℝ × EuclideanSpace ℝ (Fin k)) y₀ := by
    have e : (ContinuousLinearEquiv.refl ℝ (P × ℝ × EuclideanSpace ℝ (Fin k)) :
        P × ℝ × EuclideanSpace ℝ (Fin k) →L[ℝ] P × ℝ × EuclideanSpace ℝ (Fin k)) =
        Lc.comp (fderiv ℝ Φ y₀) :=
      ContinuousLinearMap.ext fun v => (LinearMap.congr_fun hL v).symm
    rw [e]
    exact Lc.hasFDerivAt.comp y₀ (hΦ.differentiableAt hne).hasFDerivAt
  set E := hG.toOpenPartialHomeomorph (Lc ∘ Φ) hGd hne with hE
  have hmem : E.source ∈ 𝓝 y₀ :=
    E.open_source.mem_nhds (hG.mem_toOpenPartialHomeomorph_source hGd hne)
  have hinjOn : InjOn Φ E.source := fun a ha b hb e =>
    E.injOn ha hb (show Lc (Φ a) = Lc (Φ b) by rw [e])
  obtain ⟨U, hU, hUU⟩ : ∃ U ∈ 𝓝 y₀, U ⊆ E.source := ⟨_, hmem, Subset.rfl⟩
  have hsrc : ∀ᶠ y in 𝓝 ((0 : P), t₀, a₀, a₀), y.2.2.1 ∈ φ.source ∧ y.2.2.2 ∈ φ.source := by
    have h₁ : ContinuousAt (fun y : P × ℝ × X × X => y.2.2.1) (0, t₀, a₀, a₀) := by fun_prop
    have h₂ : ContinuousAt (fun y : P × ℝ × X × X => y.2.2.2) (0, t₀, a₀, a₀) := by fun_prop
    exact Filter.Eventually.and (h₁.preimage_mem_nhds (extChartAt_source_mem_nhds a₀))
      (h₂.preimage_mem_nhds (extChartAt_source_mem_nhds a₀))
  have l₁ : Tendsto (fun y : P × ℝ × X × X => (y.1, y.2.1, φ y.2.2.1)) (𝓝 (0, t₀, a₀, a₀))
      (𝓝 y₀) := by
    refine continuousAt_fst.prodMk_nhds (((continuous_fst.comp continuous_snd).continuousAt
      ).prodMk_nhds ?_)
    exact ContinuousAt.comp (g := φ) (f := fun y : P × ℝ × X × X => y.2.2.1)
      (x := ((0 : P), t₀, a₀, a₀)) (continuousAt_extChartAt a₀) (by fun_prop)
  have l₂ : Tendsto (fun y : P × ℝ × X × X => (y.1, y.2.1, φ y.2.2.2)) (𝓝 (0, t₀, a₀, a₀))
      (𝓝 y₀) := by
    refine continuousAt_fst.prodMk_nhds (((continuous_fst.comp continuous_snd).continuousAt
      ).prodMk_nhds ?_)
    exact ContinuousAt.comp (g := φ) (f := fun y : P × ℝ × X × X => y.2.2.2)
      (x := ((0 : P), t₀, a₀, a₀)) (continuousAt_extChartAt a₀) (by fun_prop)
  filter_upwards [hsrc, l₁.eventually hU, l₂.eventually hU] with y hy h₁ h₂ e
  have eΦ : Φ (y.1, y.2.1, φ y.2.2.1) = Φ (y.1, y.2.1, φ y.2.2.2) := by
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change c (f (y.1, y.2.1, φ.symm (φ y.2.2.1))) = c (f (y.1, y.2.1, φ.symm (φ y.2.2.2)))
    rw [φ.left_inv hy.1, φ.left_inv hy.2, e]
  have h := congrArg (fun z => φ.symm z.2.2) (hinjOn (hUU h₁) (hUU h₂) eΦ)
  change φ.symm (φ y.2.2.1) = φ.symm (φ y.2.2.2) at h
  rwa [φ.left_inv hy.1, φ.left_inv hy.2] at h

end Novikov.WallSurgery.Odd
