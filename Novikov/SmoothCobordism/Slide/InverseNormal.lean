module

public import Novikov.SmoothCobordism.Slide.InverseSphere

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney

universe u v

variable {k a b : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (k + 1)) M]
  [IsManifold (manifoldModel (k + 1)) ∞ M] {N : Type v} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin b)) N] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) ∞ N]

theorem exists_frame_sign [PreconnectedSpace N] [Nonempty N] (T : N → M)
    (hT : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) (manifoldModel (k + 1)) ∞ T)
    (hTinj : ∀ y, Function.Injective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) (manifoldModel (k + 1)) T y))
    (hint : ∀ y, (manifoldModel (k + 1)).IsInteriorPoint (T y))
    (Θ : M → EuclideanSpace ℝ (Fin a))
    (hΘ : ∀ y, ContMDiffAt (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) ∞ Θ (T y))
    (hzero : ∀ y, Θ (T y) = 0)
    (hsurj : ∀ y, Function.Surjective
      (mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) Θ (T y)))
    (m : (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) ≃L[ℝ] (Fin (k + 1) → ℝ))
    (o : NormalOrientation (EuclideanSpace ℝ (Fin b)) (manifoldModel (k + 1)) T) :
    ∃ lam : ℤˣ, ∀ y, ∀ P : (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin b),
      (∀ v, P ((show EuclideanSpace ℝ (Fin b) →L[ℝ] (Fin (k + 1) → ℝ) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) (manifoldModel (k + 1)) T y) v) = v) →
      (o.sign y : ℤ) * (SignType.sign (frameDet m
        (show (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin a) from
          mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) Θ (T y)) P) : ℤ) = lam := by
  classical
  set A : N → ((Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin a)) := fun y =>
    mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin a)) Θ (T y) with hA
  set Bd : N → (EuclideanSpace ℝ (Fin b) →L[ℝ] (Fin (k + 1) → ℝ)) := fun y =>
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) (manifoldModel (k + 1)) T y with hBd
  have hAB : ∀ y v, A y (Bd y v) = 0 := by
    intro y v
    have h := mfderiv_comp y ((hΘ y).mdifferentiableAt (by simp))
      ((hT y).mdifferentiableAt (by simp))
    have h0 : Θ ∘ T = fun _ => (0 : EuclideanSpace ℝ (Fin a)) := funext hzero
    rw [h0, mfderiv_const] at h
    exact (DFunLike.congr_fun h v).symm
  have hleft : ∀ y, ∃ P : (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin b), ∀ v, P (Bd y v) = v := by
    intro y
    obtain ⟨P, hP⟩ := (Bd y : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] (Fin (k + 1) → ℝ)).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (hTinj y))
    exact ⟨LinearMap.toContinuousLinearMap P, fun v => LinearMap.congr_fun hP v⟩
  choose P hP using hleft
  set lam : N → ℤ := fun y => (o.sign y : ℤ) * (SignType.sign (frameDet m (A y) (P y)) : ℤ)
    with hlam
  have hind : ∀ y (Q : (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin b)), (∀ v, Q (Bd y v) = v) →
      frameDet m (A y) (P y) = frameDet m (A y) Q := fun y Q hQ =>
    frameDet_eq_of_leftInverse m (A y) (P y) Q (Bd y) (hsurj y) (hAB y) (hP y) hQ
  have hconst : IsLocallyConstant lam := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun y₀ => ?_
    set φ := extChartAt (manifoldModel (k + 1)) (T y₀) with hφ
    set κ := chartAt (EuclideanSpace ℝ (Fin b)) y₀ with hκ
    have hys : T y₀ ∈ (chartAt (ManifoldHalfSpace (k + 1)) (T y₀)).source := mem_chart_source _ _
    have htarget := eventually_mem_interior_target (manifoldModel (k + 1)) hys (hint y₀)
    have hsymm : φ.symm (φ (T y₀)) = T y₀ := φ.left_inv (mem_extChartAt_source _)
    set F : (Fin (k + 1) → ℝ) → EuclideanSpace ℝ (Fin a) := Θ ∘ φ.symm with hF
    set G : EuclideanSpace ℝ (Fin b) → (Fin (k + 1) → ℝ) := φ ∘ T ∘ κ.symm with hG
    have hFsm : ContDiffAt ℝ ∞ F (φ (T y₀)) := by
      have h₁ : ContMDiffAt 𝓘(ℝ, Fin (k + 1) → ℝ) (manifoldModel (k + 1)) ∞ φ.symm (φ (T y₀)) :=
        (contMDiffOn_extChartAt_symm (T y₀)).contMDiffAt htarget
      refine contMDiffAt_iff_contDiffAt.mp (ContMDiffAt.comp (I' := (manifoldModel (k + 1))) _ ?_ h₁)
      rw [hsymm]
      exact hΘ y₀
    have hκ0 : κ.symm (κ y₀) = y₀ := κ.left_inv (mem_chart_source _ _)
    have hGsm : ContDiffAt ℝ ∞ G (κ y₀) := by
      have h₁ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) ∞ κ.symm
          (κ y₀) :=
        (contMDiffOn_chart_symm (x := y₀)).contMDiffAt
          (κ.open_target.mem_nhds (κ.map_source (mem_chart_source _ _)))
      have h₂ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) (manifoldModel (k + 1)) ∞ (T ∘ κ.symm) (κ y₀) :=
        ContMDiffAt.comp (κ y₀) (by rw [hκ0]; exact hT y₀) h₁
      have h₃ : ContMDiffAt (manifoldModel (k + 1)) 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ φ ((T ∘ κ.symm) (κ y₀)) := by
        rw [comp_apply, hκ0]
        exact contMDiffAt_extChartAt' hys
      exact contMDiffAt_iff_contDiffAt.mp (ContMDiffAt.comp (I' := (manifoldModel (k + 1))) _ h₃ h₂)
    set A' : N → ((Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin a)) := fun y =>
      fderiv ℝ F (φ (T y)) with hA'
    set B' : N → (EuclideanSpace ℝ (Fin b) →L[ℝ] (Fin (k + 1) → ℝ)) := fun y =>
      fderiv ℝ G (κ y) with hB'
    have hφT : ContinuousAt (fun y => φ (T y)) y₀ :=
      (continuousAt_extChartAt (T y₀)).comp hT.continuous.continuousAt
    have hκc : ContinuousAt κ y₀ := κ.continuousAt (mem_chart_source _ _)
    have hA'c : ContinuousAt A' y₀ :=
      (hFsm.fderiv_right (m := 0) (by simp)).continuousAt.comp (f := fun y => φ (T y)) hφT
    have hB'c : ContinuousAt B' y₀ :=
      (hGsm.fderiv_right (m := 0) (by simp)).continuousAt.comp (f := κ) hκc
    set PT : N → ((Fin (k + 1) → ℝ) →L[ℝ] (Fin (k + 1) → ℝ)) := fun y =>
      mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) (chartAt (ManifoldHalfSpace (k + 1)) (T y₀)) (T y) with hPT
    set QT : N → (EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)) := fun y =>
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) κ y with hQT
    have hgood : ∀ᶠ y in 𝓝 y₀, y ∈ κ.source ∧
        T y ∈ (chartAt (ManifoldHalfSpace (k + 1)) (T y₀)).source ∧
        φ (T y) ∈ interior φ.target ∧ DifferentiableAt ℝ F (φ (T y)) ∧
        DifferentiableAt ℝ G (κ y) := by
      have h₁ : ∀ᶠ y in 𝓝 y₀, y ∈ κ.source := κ.open_source.mem_nhds (mem_chart_source _ _)
      have h₂ : ∀ᶠ y in 𝓝 y₀, T y ∈ (chartAt (ManifoldHalfSpace (k + 1)) (T y₀)).source :=
        hT.continuous.continuousAt.preimage_mem_nhds
          ((chartAt _ (T y₀)).open_source.mem_nhds hys)
      have h₃ : ∀ᶠ y in 𝓝 y₀, φ (T y) ∈ interior φ.target :=
        hφT.preimage_mem_nhds (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr htarget))
      have h₄ : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ F (φ (T y)) :=
        hφT.eventually ((hFsm.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)
          |>.mono fun _ h => h.differentiableAt one_ne_zero)
      have h₅ : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℝ G (κ y) :=
        hκc.eventually ((hGsm.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp)
          |>.mono fun _ h => h.differentiableAt one_ne_zero)
      filter_upwards [h₁, h₂, h₃, h₄, h₅] with y a b c d e using ⟨a, b, c, d, e⟩
    have hPTinj : ∀ y, T y ∈ (chartAt (ManifoldHalfSpace (k + 1)) (T y₀)).source →
        LinearMap.det (PT y : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ)) ≠ 0 := fun y hy =>
      chartDet_ne_zero (manifoldModel (k + 1)) hy (hint y)
    have hQTinj : ∀ y ∈ κ.source, Function.Injective (QT y) := fun y hy =>
      (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin b)))
        (chart_mem_atlas (EuclideanSpace ℝ (Fin b)) y₀)).mfderiv_injective hy
    have hchainA : ∀ y, T y ∈ (chartAt (ManifoldHalfSpace (k + 1)) (T y₀)).source →
        DifferentiableAt ℝ F (φ (T y)) → A y = (A' y).comp (PT y) := by
      intro y hy hFd
      have hev : Θ =ᶠ[𝓝 (T y)] F ∘ φ := by
        have h : ∀ᶠ w in 𝓝 (T y), w ∈ (chartAt (ManifoldHalfSpace (k + 1)) (T y₀)).source :=
          (chartAt _ (T y₀)).open_source.mem_nhds hy
        filter_upwards [h] with w hw
        change Θ w = Θ (φ.symm (φ w))
        rw [φ.left_inv (by rwa [hφ, extChartAt_source])]
      have h := hFd.mdifferentiableAt.hasMFDerivAt.comp (T y)
        (mdifferentiableAt_extChartAt (I := (manifoldModel (k + 1))) hy).hasMFDerivAt
      have h' := (h.congr_of_eventuallyEq hev).mfderiv
      refine h'.trans ?_
      rw [mfderiv_eq_fderiv, ← mfderiv_chartAt_eq_extChartAt (k := k) hy]
      rfl
    have hchainB : ∀ y, y ∈ κ.source →
        T y ∈ (chartAt (ManifoldHalfSpace (k + 1)) (T y₀)).source →
        DifferentiableAt ℝ G (κ y) → ∀ v, B' y (QT y v) = PT y (Bd y v) := by
      intro y hy hTy hGd v
      have hev : (φ ∘ T) =ᶠ[𝓝 y] G ∘ κ := by
        have h : ∀ᶠ w in 𝓝 y, w ∈ κ.source := κ.open_source.mem_nhds hy
        filter_upwards [h] with w hw
        change φ (T w) = φ (T (κ.symm (κ w)))
        rw [κ.left_inv hw]
      have h₁ := ((contMDiffAt_extChartAt' (I := (manifoldModel (k + 1))) (n := ∞) hTy).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp y ((hT y).mdifferentiableAt (by simp)).hasMFDerivAt
      have h₂ := (hGd.mdifferentiableAt.hasMFDerivAt.comp y
        ((mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin b)))
          (chart_mem_atlas (EuclideanSpace ℝ (Fin b)) y₀)).mdifferentiableAt hy).hasMFDerivAt
        ).congr_of_eventuallyEq hev
      have h := DFunLike.congr_fun (hasMFDerivAt_unique h₁ h₂) v
      rw [← mfderiv_chartAt_eq_extChartAt (k := k) hTy, mfderiv_eq_fderiv] at h
      exact h.symm
    set P' := P y₀ with hP'
    have hbase := hgood.self_of_nhds
    have hQ0 : QT y₀ = ContinuousLinearMap.id ℝ _ := by
      have h : (κ : N → EuclideanSpace ℝ (Fin b)) = extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) y₀ := by
        rw [hκ]
        simp
      change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) κ y₀ = _
      rw [h]
      exact mfderiv_extChartAt_self
    have hPT0 : PT y₀ = ContinuousLinearMap.id ℝ _ := by
      change mfderiv (manifoldModel (k + 1)) (manifoldModel (k + 1)) (chartAt (ManifoldHalfSpace (k + 1)) (T y₀)) (T y₀) = _
      rw [mfderiv_chartAt_eq_extChartAt (k := k) hys]
      exact mfderiv_extChartAt_self
    have hB0 : B' y₀ = Bd y₀ := by
      refine ContinuousLinearMap.ext fun v => ?_
      have h := hchainB y₀ hbase.1 hbase.2.1 hbase.2.2.2.2 v
      rw [hQ0, hPT0] at h
      exact h
    set Mx : N → (EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)) := fun y =>
      P'.comp (B' y) with hMx
    have hM0 : Mx y₀ = ContinuousLinearMap.id ℝ _ := by
      refine ContinuousLinearMap.ext fun v => ?_
      change P' (B' y₀ v) = v
      rw [hB0]
      exact hP y₀ v
    have hMc : ContinuousAt Mx y₀ := continuousAt_const.clm_comp hB'c
    have hMdet : ∀ᶠ y in 𝓝 y₀, (Mx y).det ≠ 0 := by
      refine (ContinuousLinearMap.continuous_det.continuousAt.comp hMc).eventually_ne ?_
      rw [comp_apply, hM0]
      change LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] _) ≠ 0
      rw [LinearMap.det_id]
      exact one_ne_zero
    set P'' : N → ((Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin b)) := fun y =>
      (Mx y).inverse.comp P' with hP''
    have hP''c : ContinuousAt P'' y₀ := by
      have h : ContinuousAt (fun y => (Mx y).inverse) y₀ := by
        have h₁ : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse :
            (EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b)) → _) (Mx y₀) := by
          rw [hM0]
          exact contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ _)
        exact h₁.continuousAt.comp hMc
      exact h.clm_comp continuousAt_const
    set Gd : N → ℝ := fun y => frameDet m (A' y) (P'' y) with hGd
    have hGc : ContinuousAt Gd y₀ := by
      have h : ContinuousAt (fun y => ((A' y).prod (P'' y)).comp
          (m : (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) →L[ℝ] (Fin (k + 1) → ℝ))) y₀ := by
        refine ContinuousAt.clm_comp ?_ continuousAt_const
        exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp (hA'c.prodMk hP''c)
      exact ContinuousLinearMap.continuous_det.continuousAt.comp h
    have hformula : ∀ y, y ∈ κ.source →
        T y ∈ (chartAt (ManifoldHalfSpace (k + 1)) (T y₀)).source →
        DifferentiableAt ℝ F (φ (T y)) → DifferentiableAt ℝ G (κ y) → (Mx y).det ≠ 0 →
        frameDet m (A y) (P y) * LinearMap.det
            (QT y : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin b)) =
          Gd y * LinearMap.det (PT y : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ)) := by
      intro y hy hTy hFd hGdy hMy
      have hQbij : Function.Bijective (QT y) :=
        ⟨hQTinj y hy, (LinearMap.injective_iff_surjective
          (f := (QT y : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin b)))).mp
            (hQTinj y hy)⟩
      set eQ := (LinearEquiv.ofBijective
        (QT y : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin b)) hQbij) with heQ
      set Qi : EuclideanSpace ℝ (Fin b) →L[ℝ] EuclideanSpace ℝ (Fin b) :=
        LinearMap.toContinuousLinearMap eQ.symm.toLinearMap with hQi
      set Pint := Qi.comp ((P'' y).comp (PT y)) with hPint
      have hMinv : ∀ w, (Mx y).inverse (Mx y w) = w := by
        have h : (Mx y).IsInvertible :=
          ⟨(Mx y).toContinuousLinearEquivOfDetNeZero hMy, ContinuousLinearMap.ext fun _ => rfl⟩
        exact fun w => h.inverse_apply_eq.mpr rfl
      have hPint' : ∀ v, Pint (Bd y v) = v := by
        intro v
        change eQ.symm ((Mx y).inverse (P' (PT y (Bd y v)))) = v
        rw [← hchainB y hy hTy hGdy v]
        change eQ.symm ((Mx y).inverse (Mx y (QT y v))) = v
        rw [hMinv]
        exact eQ.symm_apply_apply v
      rw [hind y Pint hPint']
      have hfac : ((A y).prod Pint).toLinearMap ∘ₗ
            (m : (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) →ₗ[ℝ] (Fin (k + 1) → ℝ)) =
          (LinearMap.prodMap LinearMap.id eQ.symm.toLinearMap) ∘ₗ
            ((((A' y).prod (P'' y)).toLinearMap ∘ₗ
              (m : (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) →ₗ[ℝ] (Fin (k + 1) → ℝ))) ∘ₗ
              ((m.symm : (Fin (k + 1) → ℝ) →ₗ[ℝ]
                  (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))) ∘ₗ
                (PT y).toLinearMap ∘ₗ
                (m : (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) →ₗ[ℝ]
                  (Fin (k + 1) → ℝ)))) := by
        refine LinearMap.ext fun w => ?_
        change (A y (m w), eQ.symm (P'' y (PT y (m w)))) =
          (A' y (m (m.symm (PT y (m w)))), eQ.symm (P'' y (m (m.symm (PT y (m w))))))
        rw [m.apply_symm_apply, hchainA y hTy hFd]
        rfl
      have hconj : LinearMap.det ((m.symm : (Fin (k + 1) → ℝ) →ₗ[ℝ]
              (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))) ∘ₗ
            (PT y : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ)) ∘ₗ
            (m : (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) →ₗ[ℝ] (Fin (k + 1) → ℝ))) =
          LinearMap.det (PT y : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ)) := by
        have h := LinearMap.det_conj (PT y : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ))
          m.symm.toLinearEquiv
        exact h
      have hdiag : LinearMap.det (LinearMap.prodMap (LinearMap.id :
            EuclideanSpace ℝ (Fin a) →ₗ[ℝ] _) eQ.symm.toLinearMap) *
          LinearMap.det (QT y : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin b)) = 1 := by
        rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, ← LinearMap.det_comp]
        have h : eQ.symm.toLinearMap ∘ₗ
            (QT y : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin b)) = LinearMap.id :=
          LinearMap.ext fun v => eQ.symm_apply_apply v
        rw [h, LinearMap.det_id]
      have e₁ : frameDet m (A y) Pint = LinearMap.det (((A y).prod Pint).toLinearMap ∘ₗ
          (m : (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) →ₗ[ℝ] (Fin (k + 1) → ℝ))) := rfl
      have e₂ : Gd y = LinearMap.det (((A' y).prod (P'' y)).toLinearMap ∘ₗ
          (m : (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) →ₗ[ℝ] (Fin (k + 1) → ℝ))) := rfl
      rw [e₁, e₂, hfac, LinearMap.det_comp, LinearMap.det_comp, hconj]
      linear_combination (LinearMap.det (((A' y).prod (P'' y)).toLinearMap ∘ₗ
          (m : (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) →ₗ[ℝ] (Fin (k + 1) → ℝ))) *
        LinearMap.det (PT y).toLinearMap) * hdiag
    have hval : ∀ᶠ y in 𝓝 y₀, lam y = (o.sign y₀ : ℤ) * (SignType.sign (Gd y) : ℤ) := by
      filter_upwards [hgood, hMdet, o.compatible y₀] with y hy hMy ho
      have hf := hformula y hy.1 hy.2.1 hy.2.2.2.1 hy.2.2.2.2 hMy
      have hp := hPTinj y hy.2.1
      have hq : LinearMap.det
          (QT y : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin b)) ≠ 0 := fun h0 =>
        (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
          (LinearMap.ker_eq_bot.mpr (hQTinj y hy.1))
      change (o.sign y : ℤ) = (o.sign y₀ : ℤ) * (SignType.sign (LinearMap.det
          (PT y : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ))) : ℤ) *
        (SignType.sign (LinearMap.det
          (QT y : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin b))) : ℤ) at ho
      have hs := congrArg (fun r : ℝ => (SignType.sign r : ℤ)) hf
      simp only [sign_mul, SignType.coe_mul] at hs
      have sq : ∀ r : ℝ, r ≠ 0 → (SignType.sign r : ℤ) * (SignType.sign r : ℤ) = 1 := by
        intro r hr
        rcases lt_or_gt_of_ne hr with h | h
        · rw [sign_neg h]
          rfl
        · rw [sign_pos h]
          rfl
      change (o.sign y : ℤ) * (SignType.sign (frameDet m (A y) (P y)) : ℤ) = _
      rw [ho]
      set sp := (SignType.sign (LinearMap.det
        (PT y : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ))) : ℤ) with hsp
      set sq' := (SignType.sign (LinearMap.det
        (QT y : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] EuclideanSpace ℝ (Fin b))) : ℤ) with hsq'
      linear_combination (o.sign y₀ : ℤ) * sp * hs +
        (o.sign y₀ : ℤ) * (SignType.sign (Gd y) : ℤ) * sq _ hp
    have hGsign : ∀ᶠ y in 𝓝 y₀, SignType.sign (Gd y) = SignType.sign (Gd y₀) := by
      have h0 : Gd y₀ ≠ 0 := by
        obtain ⟨S, hS⟩ := (A y₀ : (Fin (k + 1) → ℝ) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin a)).exists_rightInverse_of_surjective
            (LinearMap.range_eq_top.mpr (hsurj y₀))
        have h₁ := frameDet_eq_det_mul m (A y₀) (P y₀) (LinearMap.toContinuousLinearMap S) (Bd y₀)
          (hAB y₀) (hP y₀)
        have h₂ : (A y₀ : (Fin (k + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin a)) ∘ₗ
            (LinearMap.toContinuousLinearMap S :
              EuclideanSpace ℝ (Fin a) →ₗ[ℝ] (Fin (k + 1) → ℝ)) = LinearMap.id := hS
        rw [h₂, LinearMap.det_id] at h₁
        have hf := hformula y₀ hbase.1 hbase.2.1 hbase.2.2.2.1 hbase.2.2.2.2
          (by rw [hM0]
              change LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] _) ≠ 0
              rw [LinearMap.det_id]
              exact one_ne_zero)
        rw [hQ0, hPT0] at hf
        change frameDet m (A y₀) (P y₀) *
            LinearMap.det (LinearMap.id : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] _) =
          Gd y₀ * LinearMap.det (LinearMap.id : (Fin (k + 1) → ℝ) →ₗ[ℝ] _) at hf
        rw [LinearMap.det_id, LinearMap.det_id, mul_one, mul_one] at hf
        rw [← hf]
        exact left_ne_zero_of_mul_eq_one h₁
      rcases lt_or_gt_of_ne h0 with h | h
      · filter_upwards [hGc.eventually_lt_const h] with y hy
        rw [sign_neg hy, sign_neg h]
      · filter_upwards [hGc.eventually_const_lt h] with y hy
        rw [sign_pos hy, sign_pos h]
    have h₀ := hval.self_of_nhds
    filter_upwards [hval, hGsign] with y hy hs
    rw [hy, h₀, hs]
  obtain ⟨y₁⟩ : Nonempty N := inferInstance
  have hunit : IsUnit (lam y₁) := by
    refine (o.sign y₁).isUnit.mul ?_
    obtain ⟨S, hS⟩ := (A y₁ : (Fin (k + 1) → ℝ) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin a)).exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.mpr (hsurj y₁))
    have h₁ := frameDet_eq_det_mul m (A y₁) (P y₁) (LinearMap.toContinuousLinearMap S) (Bd y₁)
      (hAB y₁) (hP y₁)
    have h₂ : (A y₁ : (Fin (k + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin a)) ∘ₗ
        (LinearMap.toContinuousLinearMap S :
          EuclideanSpace ℝ (Fin a) →ₗ[ℝ] (Fin (k + 1) → ℝ)) = LinearMap.id := hS
    rw [h₂, LinearMap.det_id] at h₁
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul_eq_one h₁) with h | h
    · rw [sign_neg h]
      exact isUnit_one.neg
    · rw [sign_pos h]
      exact isUnit_one
  refine ⟨hunit.unit, fun y Q hQ => ?_⟩
  refine Eq.trans ?_ hunit.unit_spec.symm
  refine Eq.trans ?_ (hconst.apply_eq_of_preconnectedSpace y y₁)
  exact congrArg (fun r : ℝ => (o.sign y : ℤ) * (SignType.sign r : ℤ)) (hind y Q hQ).symm

end Novikov.SmoothCobordism.Slide.Inverse
