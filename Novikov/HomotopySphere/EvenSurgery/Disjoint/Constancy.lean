module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.NormalClass
public import Novikov.HomotopySphere.EvenSurgery.Disjoint.SphereTransition
public import Novikov.HomotopySphere.EvenSurgery.Disjoint.Transition

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney SmoothCobordism.Slide SmoothCobordism.Slide.Inverse

universe u

variable (q : ℕ)

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  (e : (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (q + 2))) ≃L[ℝ] EV)
  {Y : Type u} [TopologicalSpace Y] {ι : C(V, Y)} {f : HandleSphere (q + 3) → V}

theorem exists_constant_class (hι : IsOpenEmbedding ι)
    (hf : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV f)
    (oN : NormalOrientation (EuclideanSpace ℝ (Fin (q + 2))) 𝓘(ℝ, EV) f) :
    ∃ d₀ : Relative.Homology ℤ (range (ι ∘ f))ᶜ (q + 2), ∀ (y : HandleSphere (q + 3))
      (A : 𝔼 →L[ℝ] EV), Injective (A.coprod (sheetDerivative q (EV := EV) f y)) →
        IsDiscClass q ι f y A
          (((oN.sign y : ℤ) * frameSign q e A (sheetDerivative q (EV := EV) f y)) • d₀) := by
  choose d hd using exists_normalClass q e hι hf
  set δ : HandleSphere (q + 3) → Relative.Homology ℤ (range (ι ∘ f))ᶜ (q + 2) :=
    fun y => (oN.sign y : ℤ) • d y with hδ
  have hconst : IsLocallyConstant δ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    obtain ⟨A₀, hA₀⟩ := exists_complement q e hf y
    have h₀ := hd y A₀ hA₀
    set s₀ := frameSign q e A₀ (sheetDerivative q (EV := EV) f y) with hs₀
    set c := chartAt EV (f y) with hc
    obtain ⟨δ₁, hδ₁, hm⟩ := exists_radius_modelDisc q ι hf hι y (ContinuousMap.const I A₀)
      (fun _ => hA₀) (fun p => A₀ p.2) one_pos (A₀.continuous.comp continuous_snd).continuousOn
      (fun b hb => Eventually.of_forall fun w _ => by
        change ‖A₀ w - A₀ w‖ ≤ b * ‖w‖
        rw [sub_self, norm_zero]
        positivity)
    suffices ∀ᶠ u₁ in 𝓝 (0 : 𝔼), δ (sphereParam q y u₁) = δ y by
      have h := (isOpenEmbedding_sphereParam q y).map_nhds_eq 0
      rw [sphereParam_zero] at h
      rw [← h]
      exact this
    have hball : ∀ᶠ u₁ in 𝓝 (0 : 𝔼), ‖u₁‖ ≤ δ₁ := by
      filter_upwards [closedBall_mem_nhds (0 : 𝔼) hδ₁] with u hu
      exact mem_closedBall_zero_iff.1 hu
    have hcompat : ∀ᶠ u₁ in 𝓝 (0 : 𝔼), (oN.sign (sphereParam q y u₁) : ℤ) = oN.sign y *
        (SignType.sign (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV)
          (chartAt EV (f y)) (f (sphereParam q y u₁))).det : ℤ) *
        (SignType.sign (show 𝔼 →L[ℝ] 𝔼 from mfderiv 𝓘(ℝ, 𝔼) 𝓘(ℝ, 𝔼)
          (chartAt 𝔼 y) (sphereParam q y u₁)).det : ℤ) := by
      have h : Tendsto (sphereParam q y) (𝓝 0) (𝓝 y) := by
        have h' := (sphereParam q y).continuous.tendsto 0
        rwa [sphereParam_zero] at h'
      exact h.eventually (oN.compatible y)
    filter_upwards [hball, eventually_contDiffAt_chartSheet q hf y,
      eventually_frameSign q e hf y A₀ hA₀, hcompat] with u₁ hu₁ hsm hsg hcp
    obtain ⟨τ', hτd, hτ0, hτφ, hm2⟩ := exists_sphere_transition q y u₁
    set y' := sphereParam q y u₁ with hy'
    have hys : f y' ∈ c.source := hsm.1
    obtain ⟨T, hTdet, hTd, hTs⟩ := exists_transition_derivative (EV := EV) (x := f y) (z := f y') hys
    set c' := chartAt EV (f y') with hc'
    set g : 𝔼 → V := fun w => c.symm (chartSheet q (EV := EV) f y u₁ + A₀ w) with hg
    have hz : chartSheet q (EV := EV) f y u₁ ∈ c.target := c.map_source hys
    have hcs : c.symm (chartSheet q (EV := EV) f y u₁) = f y' := c.left_inv hys
    have hg0 : g 0 = f y' := by
      change c.symm (chartSheet q (EV := EV) f y u₁ + A₀ 0) = f y'
      rw [map_zero, add_zero, hcs]
    have hgs : ∀ᶠ w in 𝓝 (0 : 𝔼), ContMDiffAt 𝓘(ℝ, 𝔼) 𝓘(ℝ, EV) ∞ g w := by
      have h1 : ∀ᶠ w in 𝓝 (0 : 𝔼), chartSheet q (EV := EV) f y u₁ + A₀ w ∈ c.target :=
        (continuous_const.add A₀.continuous).continuousAt.preimage_mem_nhds
          (c.open_target.mem_nhds (by
            change chartSheet q (EV := EV) f y u₁ + A₀ 0 ∈ c.target
            rwa [map_zero, add_zero]))
      filter_upwards [h1] with w hw
      refine ContMDiffAt.comp (I' := 𝓘(ℝ, EV)) (g := c.symm)
        (f := fun w => chartSheet q (EV := EV) f y u₁ + A₀ w) w
        (contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hw)) ?_
      exact (contDiff_const.add A₀.contDiff).contDiffAt.contMDiffAt
    have hTd' : HasFDerivAt (fun z => c' (c.symm z)) T (chartSheet q (EV := EV) f y u₁) := hTd
    have hA'd : HasFDerivAt (fun w => chartAt EV (f y') (g w)) (T.comp A₀) 0 := by
      have h1 : HasFDerivAt (fun w => chartSheet q (EV := EV) f y u₁ + A₀ w) A₀ 0 :=
        A₀.hasFDerivAt.const_add _
      have h2 : HasFDerivAt (fun z => c' (c.symm z)) T
          (chartSheet q (EV := EV) f y u₁ + A₀ 0) := by rwa [map_zero, add_zero]
      exact h2.comp 0 h1
    set Du := fderiv ℝ (chartSheet q (EV := EV) f y) u₁ with hDu
    have hB' : sheetDerivative q (EV := EV) f y' = T.comp (Du.comp τ') := by
      set τ : 𝔼 → 𝔼 := fun u => chartAt 𝔼 y (sphereParam q y' u) with hτ
      have h1 : HasFDerivAt ((fun z => c' (c.symm z)) ∘ chartSheet q (EV := EV) f y ∘ τ)
          (T.comp (Du.comp τ')) 0 := by
        have h2 : HasFDerivAt (chartSheet q (EV := EV) f y) Du (τ 0) := by
          rw [show τ 0 = u₁ from hτ0]
          exact (hsm.2.differentiableAt (by simp)).hasFDerivAt
        have h3 : HasFDerivAt (fun z => c' (c.symm z)) T
            ((chartSheet q (EV := EV) f y ∘ τ) 0) := by
          change HasFDerivAt _ T (chartSheet q (EV := EV) f y (τ 0))
          rw [show τ 0 = u₁ from hτ0]
          exact hTd'
        exact h3.comp 0 (h2.comp 0 hτd)
      have h4 : chartSheet q (EV := EV) f y' =ᶠ[𝓝 0]
          (fun z => c' (c.symm z)) ∘ chartSheet q (EV := EV) f y ∘ τ := by
        have h6 : ∀ᶠ u in 𝓝 (0 : 𝔼), f (sphereParam q y' u) ∈ c.source :=
          (hf.contMDiff.continuous.comp (sphereParam q y').continuous).continuousAt.preimage_mem_nhds
            (c.open_source.mem_nhds (by
              change f (sphereParam q y' 0) ∈ c.source
              rwa [sphereParam_zero]))
        filter_upwards [hτφ, h6] with u h7 h8
        change c' (f (sphereParam q y' u)) = c' (c.symm (c (f (sphereParam q y (τ u)))))
        rw [show sphereParam q y (τ u) = sphereParam q y' u from h7, c.left_inv h8]
      exact (h1.congr_of_eventuallyEq h4).fderiv
    have hτsign : (oN.sign y' : ℤ) = (oN.sign y : ℤ) *
        (SignType.sign (LinearMap.det (T : EV →ₗ[ℝ] EV)) : ℤ) *
        (SignType.sign (LinearMap.det (τ' : 𝔼 →ₗ[ℝ] 𝔼)) : ℤ) := by
      rw [← hTs, ← hm2]
      exact hcp
    have hτdet : LinearMap.det (τ' : 𝔼 →ₗ[ℝ] 𝔼) ≠ 0 := fun h => by
      rw [h, sign_zero, SignType.coe_zero, mul_zero] at hτsign
      exact (oN.sign y').ne_zero hτsign
    have h7 : s₀ * s₀ = 1 :=
      frameSign_mul_self q e A₀ _ (frameDet_ne_zero_of_injective q e A₀ _ hA₀)
    have hDs : LinearMap.det ((A₀.coprod Du : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) ≠
        0 := fun h => by
      rw [hs₀, ← hsg, frameSign, h, sign_zero, SignType.coe_zero, mul_zero] at h7
      exact zero_ne_one h7
    have hdet := det_frame_transport q e T τ' A₀ Du
    have hinj : Injective ((T.comp A₀).coprod (sheetDerivative q (EV := EV) f y')) :=
      injective_of_frameDet_ne_zero q e _ _ (by
        rw [hB', hdet]
        exact mul_ne_zero hTdet (mul_ne_zero hDs hτdet))
    have hsA' : frameSign q e (T.comp A₀) (sheetDerivative q (EV := EV) f y') =
        (SignType.sign (LinearMap.det (T : EV →ₗ[ℝ] EV)) : ℤ) *
          (s₀ * (SignType.sign (LinearMap.det (τ' : 𝔼 →ₗ[ℝ] 𝔼)) : ℤ)) := by
      rw [hs₀, ← hsg, hB', frameSign, frameSign, hdet, sign_mul, sign_mul, SignType.coe_mul,
        SignType.coe_mul]
    have ha' := hd y' (T.comp A₀) hinj
    obtain ⟨δ₂, hδ₂, k₂⟩ :=
      isDiscClass_of_smooth q ι hf hι y' g hg0 hgs (T.comp A₀) hA'd hinj _ ha'
    obtain ⟨δ₃, hδ₃, k₃⟩ := h₀
    set ε := min δ₁ (min δ₂ δ₃) with hε
    have hε0 : 0 < ε := lt_min hδ₁ (lt_min hδ₂ hδ₃)
    let uu : C(I, 𝔼) := ⟨fun t => (t : ℝ) • u₁, continuous_subtype_val.smul continuous_const⟩
    obtain ⟨-, h₂⟩ := hm (ContinuousMap.const I ε) uu (fun _ => ⟨hε0, min_le_left _ _⟩)
      (fun t => by
        change ‖(t : ℝ) • u₁‖ ≤ δ₁
        rw [norm_smul, Real.norm_of_nonneg t.2.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans hu₁)
    have e0 : uu 0 = 0 := zero_smul ℝ u₁
    have e1 : uu 1 = u₁ := one_smul ℝ u₁
    rw [e0, e1] at h₂
    have h3 := (k₃ ε ⟨hε0, (min_le_right _ _).trans (min_le_right _ _)⟩).2.2
    have h4 := (k₂ ε ⟨hε0, (min_le_right _ _).trans (min_le_left _ _)⟩).2
    have h5 : modelDisc q ι f y ε (fun w => A₀ w) u₁ = fun v => ι (g (shrink q ε v)) :=
      funext fun _ => rfl
    have h6 : s₀ • d y =
        frameSign q e (T.comp A₀) (sheetDerivative q (EV := EV) f y') • d y' :=
      h3.symm.trans (h₂.trans ((congrArg (discClass q (range (ι ∘ f))ᶜ) h5).trans h4))
    rw [hsA'] at h6
    exact smul_eq_smul_of_sign (d y) (d y') s₀ _ _ _ _ h6 h7 hτsign
  obtain ⟨y₀⟩ : Nonempty (HandleSphere (q + 3)) := inferInstance
  refine ⟨δ y₀, fun y A hA => ?_⟩
  have e1 : δ y = δ y₀ := hconst.apply_eq_of_preconnectedSpace y y₀
  have e2 : ((oN.sign y : ℤ) * frameSign q e A (sheetDerivative q (EV := EV) f y)) • δ y₀ =
      frameSign q e A (sheetDerivative q (EV := EV) f y) • d y := by
    rw [← e1]
    change (_ * _) • ((oN.sign y : ℤ) • d y) = _
    rw [smul_smul]
    congr 1
    have h : (oN.sign y : ℤ) * (oN.sign y : ℤ) = 1 := Int.isUnit_mul_self (oN.sign y).isUnit
    linear_combination frameSign q e A (sheetDerivative q (EV := EV) f y) * h
  rw [e2]
  exact hd y A hA

end Novikov.HomotopySphere.EvenSurgery
