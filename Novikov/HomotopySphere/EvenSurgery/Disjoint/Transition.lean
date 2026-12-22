module

public import Novikov.HomotopySphere.EvenSurgery.Disjoint.DegreeSum

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric Module unitInterval
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney SmoothCobordism.Slide SmoothCobordism.Slide.Inverse

variable (q : ℕ)

local notation "𝔼" => EuclideanSpace ℝ (Fin (q + 2))

variable {EV V : Type*} [NormedAddCommGroup EV] [NormedSpace ℝ EV] [FiniteDimensional ℝ EV]
  [TopologicalSpace V] [ChartedSpace EV V] [IsManifold 𝓘(ℝ, EV) ∞ V]
  (e : (EuclideanSpace ℝ (Fin (q + 2)) × EuclideanSpace ℝ (Fin (q + 2))) ≃L[ℝ] EV)
  {f : HandleSphere (q + 3) → V}

omit [FiniteDimensional ℝ EV] in
theorem det_frame_transport (T : EV →L[ℝ] EV) (τ : 𝔼 →L[ℝ] 𝔼) (A D : 𝔼 →L[ℝ] EV) :
    LinearMap.det (((T.comp A).coprod (T.comp (D.comp τ)) : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ
        (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) =
      LinearMap.det (T : EV →ₗ[ℝ] EV) *
        (LinearMap.det ((A.coprod D : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) *
          LinearMap.det (τ : 𝔼 →ₗ[ℝ] 𝔼)) := by
  have hfac : (((T.comp A).coprod (T.comp (D.comp τ)) : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ
        (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) =
      (T : EV →ₗ[ℝ] EV) ∘ₗ (((A.coprod D : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ (e.symm : EV →ₗ[ℝ] 𝔼 × 𝔼)) ∘ₗ
        ((e.toLinearEquiv : 𝔼 × 𝔼 →ₗ[ℝ] EV) ∘ₗ
          (LinearMap.id.prodMap (τ : 𝔼 →ₗ[ℝ] 𝔼)) ∘ₗ
            (e.toLinearEquiv.symm : EV →ₗ[ℝ] 𝔼 × 𝔼))) := by
    refine LinearMap.ext fun w => ?_
    change T (A (e.symm w).1) + T (D (τ (e.symm w).2)) =
      T ((A.coprod D) (e.symm (e ((e.symm w).1, τ (e.symm w).2))))
    rw [e.symm_apply_apply]
    exact (map_add T (A (e.symm w).1) (D (τ (e.symm w).2))).symm
  rw [hfac, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_conj, LinearMap.det_prodMap,
    LinearMap.det_id, one_mul]

theorem eventually_frameSign (hf : IsSmoothSheet (EuclideanSpace ℝ (Fin (q + 2))) EV f)
    (y : HandleSphere (q + 3)) (A₀ : 𝔼 →L[ℝ] EV)
    (hA₀ : Injective (A₀.coprod (sheetDerivative q (EV := EV) f y))) :
    ∀ᶠ u in 𝓝 (0 : 𝔼), frameSign q e A₀ (fderiv ℝ (chartSheet q (EV := EV) f y) u) =
      frameSign q e A₀ (sheetDerivative q (EV := EV) f y) := by
  let G : 𝔼 → (EV →L[ℝ] EV) := fun u =>
    (A₀.coprod (fderiv ℝ (chartSheet q (EV := EV) f y) u)).comp (e.symm : EV →L[ℝ] 𝔼 × 𝔼)
  have hD : ContinuousAt (fderiv ℝ (chartSheet q (EV := EV) f y)) 0 :=
    (eventually_contDiffAt_chartSheet q hf y).self_of_nhds.2.continuousAt_fderiv (by simp)
  have hG : ContinuousAt G 0 := by
    have hGe : G = fun u => (A₀.comp (ContinuousLinearMap.fst ℝ 𝔼 𝔼) +
        (fderiv ℝ (chartSheet q (EV := EV) f y) u).comp
          (ContinuousLinearMap.snd ℝ 𝔼 𝔼)).comp (e.symm : EV →L[ℝ] 𝔼 × 𝔼) :=
      funext fun u => by
        change (A₀.coprod (fderiv ℝ (chartSheet q (EV := EV) f y) u)).comp _ = _
        rw [ContinuousLinearMap.comp_fst_add_comp_snd]
    rw [hGe]
    exact (continuousAt_const.add (hD.clm_comp continuousAt_const)).clm_comp continuousAt_const
  have h0 : (G 0).det ≠ 0 := frameDet_ne_zero_of_injective q e A₀ _ hA₀
  have hs : ContinuousAt (fun u => SignType.sign (G u).det) 0 :=
    (continuousAt_sign_of_ne_zero h0).comp (f := fun u => (G u).det)
      (ContinuousLinearMap.continuous_det.continuousAt.comp hG)
  filter_upwards [hs.preimage_mem_nhds ((isOpen_discrete
    ({SignType.sign (G 0).det} : Set SignType)).mem_nhds rfl)] with u hu
  exact congrArg (fun x : SignType => (x : ℤ)) hu

omit [FiniteDimensional ℝ EV] in
theorem mfderiv_chartAt_eq_fderiv {x z : V} (hz : z ∈ (chartAt EV x).source) :
    (show EV →L[ℝ] EV from mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (chartAt EV x) z) =
      fderiv ℝ (fun w => chartAt EV x ((chartAt EV z).symm w)) (chartAt EV z z) := by
  have h : MDifferentiableAt 𝓘(ℝ, EV) 𝓘(ℝ, EV) (chartAt EV x) z :=
    (contMDiffOn_chart.contMDiffAt (n := ∞)
      ((chartAt EV x).open_source.mem_nhds hz)).mdifferentiableAt (by simp)
  rw [h.mfderiv, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

omit [FiniteDimensional ℝ EV] in
theorem exists_transition_derivative (x z : V) (hz : z ∈ (chartAt EV x).source) :
    ∃ T : EV →L[ℝ] EV, LinearMap.det (T : EV →ₗ[ℝ] EV) ≠ 0 ∧
      HasFDerivAt (fun w => chartAt EV z ((chartAt EV x).symm w)) T (chartAt EV x z) ∧
      SignType.sign (LinearMap.det ((show EV →L[ℝ] EV from
          mfderiv 𝓘(ℝ, EV) 𝓘(ℝ, EV) (chartAt EV x) z) : EV →ₗ[ℝ] EV)) =
        SignType.sign (LinearMap.det (T : EV →ₗ[ℝ] EV)) := by
  set c := chartAt EV x with hc
  set c' := chartAt EV z with hc'
  have hzt : c z ∈ c.target := c.map_source hz
  have hcs : c.symm (c z) = z := c.left_inv hz
  have hcs' : z ∈ c'.source := mem_chart_source _ _
  set Ψ : EV → EV := fun w => c' (c.symm w) with hΨ
  set Ψi : EV → EV := fun w => c (c'.symm w) with hΨi
  have hΨz : Ψ (c z) = c' z := congrArg c' hcs
  have hΨs : ContDiffAt ℝ ∞ Ψ (c z) := by
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, EV)) (g := c')
      (f := c.symm) (c z) ?_ ?_)
    · rw [hcs]
      exact contMDiffOn_chart.contMDiffAt (c'.open_source.mem_nhds hcs')
    · exact contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hzt)
  have hΨis : ContDiffAt ℝ ∞ Ψi (c' z) := by
    have h1 : c'.symm (c' z) = z := c'.left_inv hcs'
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (I' := 𝓘(ℝ, EV)) (g := c)
      (f := c'.symm) (c' z) ?_ ?_)
    · rw [h1]
      exact contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds hz)
    · exact contMDiffOn_chart_symm.contMDiffAt (c'.open_target.mem_nhds (c'.map_source hcs'))
  set T := fderiv ℝ Ψ (c z) with hT
  set T₂ := fderiv ℝ Ψi (c' z) with hT₂
  have hTd : HasFDerivAt Ψ T (c z) := (hΨs.differentiableAt (by simp)).hasFDerivAt
  have hT₂d : HasFDerivAt Ψi T₂ (Ψ (c z)) := by
    rw [hΨz]
    exact (hΨis.differentiableAt (by simp)).hasFDerivAt
  have hTT : T₂.comp T = ContinuousLinearMap.id ℝ EV := by
    have h1 : ∀ᶠ w in 𝓝 (c z), Ψi (Ψ w) = w := by
      have h2 : ∀ᶠ w in 𝓝 (c z), c.symm w ∈ c'.source :=
        (c.continuousAt_symm hzt).preimage_mem_nhds (c'.open_source.mem_nhds (by
          rw [hcs]
          exact hcs'))
      filter_upwards [h2, c.open_target.mem_nhds hzt] with w h3 h4
      change c (c'.symm (c' (c.symm w))) = w
      rw [c'.left_inv h3, c.right_inv h4]
    have h5 : HasFDerivAt (id : EV → EV) (T₂.comp T) (c z) :=
      (hT₂d.comp (c z) hTd).congr_of_eventuallyEq (h1.mono fun w hw => hw.symm)
    exact h5.unique (hasFDerivAt_id _)
  have hdet : LinearMap.det (T₂ : EV →ₗ[ℝ] EV) * LinearMap.det (T : EV →ₗ[ℝ] EV) = 1 := by
    have h1 : (T₂ : EV →ₗ[ℝ] EV) ∘ₗ (T : EV →ₗ[ℝ] EV) = LinearMap.id :=
      congrArg ContinuousLinearMap.toLinearMap hTT
    rw [← LinearMap.det_comp, h1, LinearMap.det_id]
  refine ⟨T, right_ne_zero_of_mul_eq_one hdet, hTd, ?_⟩
  refine (congrArg (fun L : EV →L[ℝ] EV => SignType.sign (LinearMap.det (L : EV →ₗ[ℝ] EV)))
    (mfderiv_chartAt_eq_fderiv hz)).trans ?_
  change SignType.sign (LinearMap.det (T₂ : EV →ₗ[ℝ] EV)) =
    SignType.sign (LinearMap.det (T : EV →ₗ[ℝ] EV))
  have h9 := congrArg SignType.sign hdet
  rw [sign_mul, sign_one] at h9
  revert h9
  cases SignType.sign (LinearMap.det (T₂ : EV →ₗ[ℝ] EV)) <;>
    cases SignType.sign (LinearMap.det (T : EV →ₗ[ℝ] EV)) <;> decide

end Novikov.HomotopySphere.EvenSurgery
