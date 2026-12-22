module

public import Novikov.SmoothCobordism.Slide.InverseLowBasic
public import Novikov.SmoothCobordism.HandleHomology.Disc

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s α β : ℕ}
  {x : c.total} {f : c.MorseFunction} {ξ : f.GradientLikeField}

theorem low_local (m : Marking ξ q s α β x) {g : c.MorseFunction} (η : g.GradientLikeField)
    {E : Type u} [TopologicalSpace E] (p : C(E, c.total)) (hcov : IsCoveringMap p)
    (L : LevelCharts η (1 / 4) (ULift.{u} (Fin β))) (i : Fin α) (T₁ : ℝ)
    (F₁ : C(HandleSphere (q + 3), p ⁻¹' {y | L.lowered y < 1 / 4 - L.ε}))
    (hF₁p : ∀ θ, p (F₁ θ).1 = flow η (-T₁) (m.level.incl (m.sphere i θ)))
    (hlow : ∀ θ, L.lowered (flow η (-T₁) (m.level.incl (m.sphere i θ))) < 1 / 4 - L.ε)
    (hP : ∀ y ∈ range m.low, g y = 1 / 4) (j : Fin β) {χ : Model k (q + 2) → c.total}
    (hM : IsModel η χ (1 / 4) L.ε)
    (hopenχ : ∀ N ⊆ modelBall k (q + 2) L.ε, IsOpen N → IsOpen (χ '' N))
    (hinj : InjOn χ (modelBall k (q + 2) L.ε))
    (hinv : ∀ z ∈ modelBall k (q + 2) L.ε, ∃ ζ : c.total → Model k (q + 2),
      ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, Model k (q + 2)) ∞ ζ (χ z) ∧
        ∀ᶠ z' in 𝓝 z, ζ (χ z') = z')
    (hlowered : ∀ z ∈ modelBall k (q + 2) L.ε, L.lowered (χ z) =
      1 / 4 - ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 - bump L.ε (radius z))
    (J : C(modelTotal k (q + 2) L.ε, p ⁻¹' {y | L.lowered y < 1 / 4 - L.ε}))
    (hJp : ∀ z, p (J z).1 = χ z.1)
    (hJA : MapsTo J (modelSub k (q + 2) L.ε) (sublevelPair p {y | g y < 1 / 4 - L.ε}
      {y | L.lowered y < 1 / 4 - L.ε}))
    (θ : HandleSphere (q + 3)) (p' : HandleSphere (s + 4)) (h : m.sphere i θ = m.belt j p')
    (w₀ : EuclideanSpace ℝ (Fin (k + 2 - (q + 2)))) (hw₀2 : ‖w₀‖ ^ 2 < L.ε / 2)
    (hwe : flow η (-T₁) (m.level.incl (m.belt j p')) = χ (0, w₀))
    (hJ₀ : ∀ z : modelTotal k (q + 2) L.ε, z.1 = (0, w₀) → (F₁ θ).1 = (J z).1)
    (Θ : m.level.manifold → EuclideanSpace ℝ (Fin (q + 2)))
    (hΘdef : ∀ y, Θ y = (invFunOn χ (modelBall k (q + 2) L.ε)
      (flow η (-T₁) (m.level.incl y))).1)
    (hΘs : ContMDiffAt (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) ∞ Θ
      (m.belt j p'))
    (hΘsurj : Surjective (mfderiv (manifoldModel (k + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) Θ (m.belt j p')))
    (hΘ0 : ∀ y, Θ (m.belt j y) = 0) (lam : ℤˣ)
    (hlam : ∀ P : (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (s + 3)),
      (∀ v, P ((show EuclideanSpace ℝ (Fin (s + 3)) →L[ℝ] (Fin (k + 1) → ℝ) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) (m.belt j) p') v)
          = v) →
      ((m.normal j).sign p' : ℤ) * (SignType.sign (frameDet m.model
        (show (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) from
          mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) Θ
            (m.belt j p')) P) : ℤ) = lam)
    {R₀ : ℝ} (hR : 0 < R₀)
    (β₀ : C(Fin (q + 2) → ℝ, HandleHomology.ball (q + 2) L.ε))
    (hβ₀ : ∀ w : Fin (q + 2) → ℝ, ‖w‖ ≤ R₀ → (β₀ w).1 = (chartEquiv q).symm w)
    (hβm : MapsTo β₀ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) (punctured (q + 2) L.ε))
    (γ : Relative.Homology ℤ (annulus (q + 2) L.ε) (q + 2))
    (hap : MapsTo (ContinuousMap.id (HandleHomology.ball (q + 2) L.ε)) (annulus (q + 2) L.ε)
      (punctured (q + 2) L.ε))
    (hγ : (Relative.inducedMap ℤ (annulus (q + 2) L.ε) (punctured (q + 2) L.ε)
        (ContinuousMap.id _) hap).homologyMap (q + 2) γ =
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) (punctured (q + 2) L.ε) β₀
        hβm).homologyMap (q + 2) (localStandardClass (q + 2)))
    (hmi : MapsTo (modelInclusion k (q + 2) L.pos) (annulus (q + 2) L.ε)
      (modelSub k (q + 2) L.ε))
    (hAW : {y | g y < 1 / 4 - L.ε} ⊆
      {y | y ∈ {y | L.lowered y < 1 / 4 - L.ε} ∧ y ∉ attracted η (range m.low)}) :
    ∃ ψ : C(Fin (q + 2) → ℝ, HandleSphere (q + 3)), ψ 0 = θ ∧
      (∃ hψ : MapsTo ψ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) ({θ}ᶜ : Set (HandleSphere (q + 3))),
        (Relative.inducedMap ℤ _ _ ψ hψ).homologyMap (q + 2) (localStandardClass (q + 2)) =
          chartClass q θ) ∧
      ∃ hF₁ : MapsTo (F₁.comp ψ) ({0}ᶜ : Set (Fin (q + 2) → ℝ))
          (sublevelPair p {y | y ∈ {y | L.lowered y < 1 / 4 - L.ε} ∧
            y ∉ attracted η (range m.low)} {y | L.lowered y < 1 / 4 - L.ε}),
        ∃ δ : ℤ, ((m.orient i).sign θ : ℤ) * δ = (lam : ℤ) *
            intersectionSign m.model (m.orient i) (m.normal j) (m.sphere i) θ p' ∧
          (Relative.inducedMap ℤ _ _ (F₁.comp ψ) hF₁).homologyMap (q + 2)
              (localStandardClass (q + 2)) =
            δ • (tripleOut p (Y := {y | L.lowered y < 1 / 4 - L.ε}) hAW).homologyMap (q + 2)
              ((Relative.inducedMap ℤ _ _ J hJA).homologyMap (q + 2)
                ((Relative.inducedMap ℤ (annulus (q + 2) L.ε) (modelSub k (q + 2) L.ε)
                  (modelInclusion k (q + 2) L.pos) hmi).homologyMap (q + 2) γ)) := by
  have hpos := L.pos
  let A : Set c.total := {y | g y < 1 / 4 - L.ε}
  let S₃ : Set c.total := {y | L.lowered y < 1 / 4 - L.ε}
  let W₁ : Set c.total := {y | y ∈ S₃ ∧ y ∉ attracted η (range m.low)}
  let γ' := (Relative.inducedMap ℤ (annulus (q + 2) L.ε) (modelSub k (q + 2) L.ε)
    (modelInclusion k (q + 2) L.pos) hmi).homologyMap (q + 2) γ
  have hw₀ : ((0, w₀) : Model k (q + 2)) ∈ modelBall k (q + 2) L.ε := by
    rw [mem_modelBall_iff]
    change ‖(0 : EuclideanSpace ℝ (Fin (q + 2)))‖ ^ 2 + 2 * ‖w₀‖ ^ 2 < 2 * L.ε
    rw [norm_zero]
    linarith
  set S : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] (Fin (k + 1) → ℝ) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (manifoldModel (k + 1)) (m.sphere i) θ
    with hS
  set Tb : EuclideanSpace ℝ (Fin (s + 3)) →L[ℝ] (Fin (k + 1) → ℝ) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) (m.belt j) p'
    with hTb'
  set Aθ : (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) :=
    mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (Θ) (m.belt j p')
    with hAθ
  have hsph : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (manifoldModel (k + 1)) ∞
      (m.sphere i) := (m.isSmoothEmbedding_sphere i).isImmersion.contMDiff
  have hΘθ : MDifferentiableAt (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
      (Θ) (m.sphere i θ) := by
    rw [h]
    exact hΘs.mdifferentiableAt (by simp)
  have hcompd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (Θ ∘ m.sphere i) θ = Aθ.comp S := by
    rw [mfderiv_comp θ hΘθ (hsph.mdifferentiableAt (by simp)), h]
    rfl
  have hchart : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (q + 2)) =>
      Θ (m.sphere i ((chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ).symm u)))
      (Aθ.comp S) 0 := by
    have h1 := (hΘθ.comp θ (hsph.mdifferentiableAt (by simp))).hasMFDerivAt.2
    rw [hcompd, modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h1
    have e0 : extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) θ θ = 0 := by
      simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
        ModelWithCorners.toPartialEquiv_coe, OpenPartialHomeomorph.toFun_eq_coe,
        modelWithCornersSelf_coe, Function.comp_apply, id_eq]
      exact chartAt_self_sphere q θ
    rw [e0] at h1
    exact h1
  set G : (Fin (q + 2) → ℝ) → (Fin (q + 2) → ℝ) := fun v =>
    chartEquiv q (Θ (m.sphere i (sphereChart q θ v))) with hG
  set Lθ : (Fin (q + 2) → ℝ) →L[ℝ] (Fin (q + 2) → ℝ) :=
    (chartEquiv q : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] (Fin (q + 2) → ℝ)).comp
      ((Aθ.comp S).comp ((chartEquiv q).symm :
        (Fin (q + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)))) with hLθ
  have hGd : HasFDerivAt G Lθ 0 := by
    have h1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin (q + 2)) =>
        Θ (m.sphere i ((chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ).symm u)))
        (Aθ.comp S) ((chartEquiv q).symm 0) := by
      rw [map_zero]
      exact hchart
    exact ((chartEquiv q).hasFDerivAt).comp 0 (h1.comp 0 (chartEquiv q).symm.hasFDerivAt)
  have hAT : ∀ v, Aθ (Tb v) = 0 := by
    intro v
    have h1 := mfderiv_comp p' (hΘs.mdifferentiableAt (by simp))
      ((m.isSmoothEmbedding_belt j).isImmersion.contMDiff.mdifferentiableAt (by simp))
    have e0 : Θ ∘ m.belt j = fun _ => (0 : EuclideanSpace ℝ (Fin (q + 2))) :=
      funext hΘ0
    rw [e0, mfderiv_const] at h1
    exact (DFunLike.congr_fun h1 v).symm
  have hASsurj : Surjective (Aθ.comp S) := by
    intro u
    obtain ⟨w, hw⟩ := hΘsurj u
    obtain ⟨ab, hab⟩ := m.isTransverse i j θ p' h w
    refine ⟨ab.1, ?_⟩
    have e1 : S ab.1 + Tb ab.2 = w := hab
    have e2 : Aθ w = u := hw
    rw [← e1, map_add, hAT, add_zero] at e2
    exact e2
  have hdet : LinearMap.det ((Aθ.comp S : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin (q + 2))) : EuclideanSpace ℝ (Fin (q + 2)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (q + 2))) ≠ 0 :=
    (LinearEquiv.ofBijective _ ⟨LinearMap.injective_iff_surjective.2 hASsurj,
      hASsurj⟩).isUnit_det'.ne_zero
  have hLdet : Lθ.det = LinearMap.det ((Aθ.comp S : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin (q + 2))) : EuclideanSpace ℝ (Fin (q + 2)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (q + 2))) :=
    LinearMap.det_conj ((Aθ.comp S : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin (q + 2))) : EuclideanSpace ℝ (Fin (q + 2)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (q + 2))) (chartEquiv q).toLinearEquiv
  have hLne : Lθ.det ≠ 0 := by
    rw [hLdet]
    exact hdet
  set δ : ℤ := (SignType.sign Lθ.det : ℤ) with hδ
  have hsign : ((m.orient i).sign θ : ℤ) * δ = (lam : ℤ) *
      intersectionSign m.model (m.orient i) (m.normal j) (m.sphere i) θ p' := by
    obtain ⟨P, hPl⟩ := (Tb : EuclideanSpace ℝ (Fin (s + 3)) →ₗ[ℝ] (Fin (k + 1) → ℝ))
      |>.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ((m.isSmoothEmbedding_belt j).isImmersion.mfderiv_injective (by simp) p'))
    set Pc : (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (s + 3)) :=
      LinearMap.toContinuousLinearMap P with hPc
    have hPT : ∀ v, Pc (Tb v) = v := fun v => LinearMap.congr_fun hPl v
    have h1 := hlam Pc hPT
    have h2 := frameDet_eq_det_mul m.model Aθ Pc S Tb hAT hPT
    have hI : intersectionSign m.model (m.orient i) (m.normal j) (m.sphere i) θ p' =
        ((m.orient i).sign θ : ℤ) * ((m.normal j).sign p' : ℤ) *
          (SignType.sign (LinearMap.det (sumMap S Tb ∘ₗ (m.model.symm :
            (Fin (k + 1) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin (q + 2)) ×
              EuclideanSpace ℝ (Fin (s + 3)))))) : ℤ) := rfl
    have h3 : δ = (SignType.sign (frameDet m.model Aθ Pc) : ℤ) *
        (SignType.sign (LinearMap.det (sumMap S Tb ∘ₗ (m.model.symm :
          (Fin (k + 1) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin (q + 2)) ×
            EuclideanSpace ℝ (Fin (s + 3)))))) : ℤ) := by
      rw [hδ, hLdet, ← SignType.coe_mul, ← sign_mul, h2]
      rfl
    have h4 : ((m.normal j).sign p' : ℤ) * ((m.normal j).sign p' : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    rw [hI, h3, ← h1]
    linear_combination (-(((m.orient i).sign θ : ℤ) *
      (SignType.sign (frameDet m.model Aθ Pc) : ℤ) *
      (SignType.sign (LinearMap.det (sumMap S Tb ∘ₗ (m.model.symm :
        (Fin (k + 1) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin (q + 2)) ×
          EuclideanSpace ℝ (Fin (s + 3)))))) : ℤ))) * h4
  set Y : (Fin (q + 2) → ℝ) → c.total := fun v =>
    flow η (-T₁) (m.level.incl (m.sphere i (sphereChart q θ v))) with hY
  have hYc : Continuous Y := (continuous_flow_point η (-T₁)).comp
    ((m.continuous_incl_sphere i).comp (sphereChart q θ).continuous)
  have hY0 : Y 0 = χ (0, w₀) := by
    change flow η (-T₁) (m.level.incl (m.sphere i (sphereChart q θ 0))) = _
    rw [sphereChart_zero, h, hwe]
  have hG0 : G 0 = 0 := by
    change chartEquiv q (Θ (m.sphere i (sphereChart q θ 0))) = 0
    rw [sphereChart_zero, h, hΘ0, map_zero]
  have hz₀ : ((0, w₀) : Model k (q + 2)) ∈ nearSet k (q + 2) L.ε := by
    refine ⟨?_, hw₀2⟩
    change ‖(0 : EuclideanSpace ℝ (Fin (q + 2)))‖ ^ 2 < L.ε
    rw [norm_zero]
    simpa using hpos
  have hnbhd : ∀ᶠ v in 𝓝 (0 : Fin (q + 2) → ℝ), Y v ∈ χ '' nearSet k (q + 2) L.ε ∧
      ‖G v‖ < R₀ ∧ (v ≠ 0 → G v ≠ 0) := by
    have h1 : ∀ᶠ v in 𝓝 (0 : Fin (q + 2) → ℝ), Y v ∈ χ '' nearSet k (q + 2) L.ε :=
      hYc.continuousAt.eventually_mem ((hopenχ _ nearSet_subset isOpen_nearSet).mem_nhds
        ⟨(0, w₀), hz₀, hY0.symm⟩)
    have h2 : ∀ᶠ v in 𝓝 (0 : Fin (q + 2) → ℝ), ‖G v‖ < R₀ :=
      hGd.continuousAt.norm.eventually_lt_const (show ‖G 0‖ < R₀ by rw [hG0, norm_zero]; exact hR)
    have h3 : ∀ᶠ v in 𝓝 (0 : Fin (q + 2) → ℝ), v ≠ 0 → G v ≠ 0 := by
      set E := (LinearEquiv.ofBijective (Lθ : (Fin (q + 2) → ℝ) →ₗ[ℝ] (Fin (q + 2) → ℝ))
        ⟨LinearMap.ker_eq_bot.1 (by
          by_contra hc
          exact hLne (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hc)),
          LinearMap.injective_iff_surjective.1 (LinearMap.ker_eq_bot.1 (by
            by_contra hc
            exact hLne (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hc)))⟩).toContinuousLinearEquiv
      have hE : HasFDerivAt G (E : (Fin (q + 2) → ℝ) →L[ℝ] (Fin (q + 2) → ℝ)) 0 := hGd
      have h4 := hE.eventually_ne (c := G 0) ⟨_, E.antilipschitzWith⟩
      rw [eventually_nhdsWithin_iff] at h4
      exact h4.mono fun v hv hv0 => hG0 ▸ hv hv0
    exact h1.and (h2.and h3)
  obtain ⟨δ₀, hδ₀, hnb⟩ := Metric.eventually_nhds_iff.1 hnbhd
  set r : ℝ := δ₀ / 2 with hr
  have hr0 : 0 < r := half_pos hδ₀
  set ρ := ballRetraction (q + 2) r hr0 with hρ
  have hρd : ∀ v, dist (ρ v) 0 < δ₀ := fun v => by
    rw [dist_zero_right]
    exact (norm_ballRetraction_le hr0 v).trans_lt (half_lt_self hδ₀)
  have hρ0 : ρ 0 = 0 := ballRetraction_of_norm_le hr0 (by rw [norm_zero]; exact hr0.le)
  have hρne : ∀ v, v ≠ 0 → ρ v ≠ 0 := fun v hv => punctureMap_ballRetraction _ _ hr0 hv
  set ψ : C(Fin (q + 2) → ℝ, HandleSphere (q + 3)) := (sphereChart q θ).comp ρ with hψdef
  have hψ0 : ψ 0 = θ := by
    change sphereChart q θ (ρ 0) = θ
    rw [hρ0, sphereChart_zero]
  have hψm : MapsTo ψ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) ({θ}ᶜ : Set (HandleSphere (q + 3))) :=
    (mapsTo_sphereChart q θ).comp (punctureMap_ballRetraction (q + 2) r hr0)
  have hψc : (Relative.inducedMap ℤ _ _ ψ hψm).homologyMap (q + 2)
      (localStandardClass (q + 2)) = chartClass q θ := by
    refine (WallSurgery.Odd.relativeMap_comp ({0}ᶜ : Set (Fin (q + 2) → ℝ)) {0}ᶜ
      ({θ}ᶜ : Set (HandleSphere (q + 3))) ρ (sphereChart q θ)
      (punctureMap_ballRetraction (q + 2) r hr0) (mapsTo_sphereChart q θ) (q + 2) _).symm.trans ?_
    have h1 : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) {0}ᶜ ρ
        (punctureMap_ballRetraction (q + 2) r hr0)).homologyMap (q + 2)
          (localStandardClass (q + 2)) = localStandardClass (q + 2) := by
      change punctureHomologyMap ρ (punctureMap_ballRetraction (q + 2) r hr0) (q + 2) _ = _
      rw [punctureHomologyMap_eq_localDegree_smul, localDegree_ballRetraction, one_smul]
    rw [h1]
    rfl
  have hz : ∀ v, ∃ z ∈ nearSet k (q + 2) L.ε, χ z = Y (ρ v) := fun v =>
    (hnb (hρd v)).1
  set κθ : (Fin (q + 2) → ℝ) → Model k (q + 2) := fun v =>
    invFunOn χ (modelBall k (q + 2) L.ε) (Y (ρ v)) with hκθ
  have hκ : ∀ v, κθ v ∈ nearSet k (q + 2) L.ε ∧ χ (κθ v) = Y (ρ v) := by
    intro v
    obtain ⟨z, hz1, hz2⟩ := hz v
    have e1 : κθ v = z := by
      change invFunOn χ (modelBall k (q + 2) L.ε) (Y (ρ v)) = z
      rw [← hz2, hinj.leftInvOn_invFunOn (nearSet_subset hz1)]
    rw [e1]
    exact ⟨hz1, hz2⟩
  have hκc : Continuous κθ := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    have h1 := contMDiffAt_invFunOn_chart (isOpen_modelBall _ _ _) (hopenχ) hinj
      hinv (nearSet_subset (hκ v).1)
    rw [(hκ v).2] at h1
    exact ContinuousAt.comp (g := invFunOn χ (modelBall k (q + 2) L.ε))
      (f := fun v => Y (ρ v)) h1.continuousAt (hYc.comp ρ.continuous).continuousAt
  have hu : ∀ v, chartEquiv q (κθ v).1 = G (ρ v) := fun v => by
    change _ = chartEquiv q (Θ (m.sphere i (sphereChart q θ (ρ v))))
    rw [hΘdef]
  have hune : ∀ v, v ≠ 0 → (κθ v).1 ≠ 0 := fun v hv h0 => by
    refine (hnb (hρd v)).2.2 (hρne v hv) ?_
    rw [← hu, h0, map_zero]
  have hsm : ∀ (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ v,
      ‖a • (κθ v).2‖ ^ 2 ≤ ‖(κθ v).2‖ ^ 2 := by
    intro a ha ha1 v
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_left (norm_nonneg _) ha1
  have hnear' : ∀ (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ v,
      (((κθ v).1, a • (κθ v).2) : Model k (q + 2)) ∈ nearSet k (q + 2) L.ε := fun a ha ha1 v =>
    ⟨(hκ v).1.1, (hsm a ha ha1 v).trans_lt (hκ v).1.2⟩
  have htot : ∀ (a : ℝ), 0 ≤ a → a ≤ 1 → ∀ v,
      (((κθ v).1, a • (κθ v).2) : Model k (q + 2)) ∈ modelTotal k (q + 2) L.ε := by
    intro a ha ha1 v
    have h1 := hsm a ha ha1 v
    have h2 := (hκ v).1.1
    have h3 := (hκ v).1.2
    have h4 : radius (((κθ v).1, a • (κθ v).2) : Model k (q + 2)) ≤ radius (κθ v) := by
      unfold radius
      change ‖(κθ v).1‖ ^ 2 + 2 * ‖a • (κθ v).2‖ ^ 2 ≤ _
      linarith
    have h5 := antitone_bump L.ε h4
    have h6 : L.lowered (Y (ρ v)) < 1 / 4 - L.ε := hlow _
    rw [← (hκ v).2, hlowered _ (nearSet_subset (hκ v).1)] at h6
    refine ⟨?_, ?_⟩
    · unfold radius
      change ‖(κθ v).1‖ ^ 2 + 2 * ‖a • (κθ v).2‖ ^ 2 < 2 * L.ε
      linarith
    · change ‖a • (κθ v).2‖ ^ 2 - ‖(κθ v).1‖ ^ 2 -
        bump L.ε (radius (((κθ v).1, a • (κθ v).2) : Model k (q + 2))) < -L.ε
      linarith
  let H : C(unitInterval × (Fin (q + 2) → ℝ), modelTotal k (q + 2) L.ε) :=
    ⟨fun z => ⟨((κθ z.2).1, (1 - (z.1 : ℝ)) • (κθ z.2).2),
        htot _ (sub_nonneg.2 z.1.2.2) (sub_le_self _ z.1.2.1) z.2⟩,
      (((continuous_fst.comp (hκc.comp continuous_snd)).prodMk
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (continuous_snd.comp (hκc.comp continuous_snd))))).subtype_mk _⟩
  let κ₀ : C(Fin (q + 2) → ℝ, modelTotal k (q + 2) L.ε) :=
    H.comp ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _))
  let κ₁ : C(Fin (q + 2) → ℝ, modelTotal k (q + 2) L.ε) :=
    H.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id _))
  set C : Set (modelTotal k (q + 2) L.ε) :=
    {z | χ z.1 ∉ attracted η (range m.low)} with hC
  have hHC : ∀ (a : unitInterval), ∀ v ∈ ({0}ᶜ : Set (Fin (q + 2) → ℝ)), H (a, v) ∈ C := by
    intro a v hv hatt'
    have h1 : (((κθ v).1, (1 - (a : ℝ)) • (κθ v).2) : Model k (q + 2)).1 = 0 :=
      hM.eq_zero_of_mem hP (z := ((κθ v).1, (1 - (a : ℝ)) • (κθ v).2))
        (hnear' _ (sub_nonneg.2 a.2.2) (sub_le_self _ a.2.1) v) hatt'
    exact hune v hv h1
  have hκ₀C : MapsTo κ₀ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) C := fun v hv => hHC 0 v hv
  have hκ₁C : MapsTo κ₁ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) C := fun v hv => hHC 1 v hv
  have hjC : MapsTo J C (sublevelPair p W₁ S₃) := fun z hz => by
    refine ⟨(J z).2, ?_⟩
    rw [hJp]
    exact hz
  have hlift : F₁.comp ψ = J.comp κ₀ := by
    have h1 : Continuous fun v => (F₁ (ψ v)).1 :=
      continuous_subtype_val.comp (F₁.continuous.comp ψ.continuous)
    have h2 : Continuous fun v => (J (κ₀ v)).1 :=
      continuous_subtype_val.comp (J.continuous.comp κ₀.continuous)
    have eκ : ∀ v, (κ₀ v).1 = κθ v := fun v => by
      change (((κθ v).1, (1 - ((0 : unitInterval) : ℝ)) • (κθ v).2) : Model k (q + 2)) = κθ v
      rw [Set.Icc.coe_zero, sub_zero, one_smul]
    have h3 : ∀ v, p (F₁ (ψ v)).1 = p (J (κ₀ v)).1 := fun v => by
      rw [hJp, eκ, (hκ v).2, hF₁p]
      rfl
    have h4 : (F₁ (ψ 0)).1 = (J (κ₀ 0)).1 := by
      have e3 : κθ 0 = (0, w₀) := by
        change invFunOn χ (modelBall k (q + 2) L.ε) (Y (ρ 0)) = _
        have e4 : Y (ρ 0) = χ (0, w₀) := by
          rw [hρ0, hY0]
        rw [e4, hinj.leftInvOn_invFunOn hw₀]
      rw [hψ0]
      exact hJ₀ _ ((eκ 0).trans e3)
    have h5 := hcov.eq_of_comp_eq h1 h2 (funext h3) 0 h4
    exact ContinuousMap.ext fun v => Subtype.ext (congrFun h5 v)
  have hF₁m : MapsTo (F₁.comp ψ) ({0}ᶜ : Set (Fin (q + 2) → ℝ)) (sublevelPair p W₁ S₃) := by
    rw [hlift]
    exact hjC.comp hκ₀C
  refine ⟨ψ, hψ0, ⟨hψm, hψc⟩, hF₁m, δ, hsign, ?_⟩
  set Gρ : C(Fin (q + 2) → ℝ, Fin (q + 2) → ℝ) := ⟨fun v => G (ρ v), by
    have e1 : (fun v => G (ρ v)) = fun v => chartEquiv q (κθ v).1 := funext fun v => (hu v).symm
    rw [e1]
    exact (chartEquiv q).continuous.comp (continuous_fst.comp hκc)⟩ with hGρ
  have hGρp : PunctureMap Gρ := fun v hv => (hnb (hρd v)).2.2 (hρne v hv)
  have hdeg : localDegree Gρ hGρp = δ := by
    refine localDegree_eq_sign_det Gρ hGρp ?_ Lθ ?_ hLne
    · change G (ρ 0) = 0
      rw [hρ0, hG0]
    · refine hGd.congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : Fin (q + 2) → ℝ) hr0] with v hv
      change G (ρ v) = G v
      rw [show ρ v = v from ballRetraction_of_norm_le hr0 (by rwa [← dist_zero_right])]
  have hinclC : MapsTo (modelInclusion k (q + 2) hpos) (punctured (q + 2) L.ε) C := by
    intro u hu0
    have h1 : (((u.1, 0) : Model k (q + 2))) ∈ modelBall k (q + 2) L.ε :=
      (modelInclusion k (q + 2) hpos u).2.1
    obtain ⟨s', -, hs'⟩ := hM.exists_lt h1 hu0 (by
      change ‖(0 : EuclideanSpace ℝ (Fin (k + 2 - (q + 2))))‖ ^ 2 < L.ε / 2
      rw [norm_zero]
      simpa using half_pos hpos)
    exact notMem_attracted η hP hs'
  have hsubC : MapsTo (ContinuousMap.id (modelTotal k (q + 2) L.ε)) (modelSub k (q + 2) L.ε)
      C := by
    intro z hz'
    change ‖z.1.2‖ ^ 2 - ‖z.1.1‖ ^ 2 < -L.ε at hz'
    refine notMem_attracted η hP (s := 0) ?_
    rw [neg_zero, flow_zero]
    change g (χ z.1) < 1 / 4
    rw [hM.value _ (show z.1 ∈ modelBall k (q + 2) L.ε from z.2.1)]
    linarith
  have hβ1 : κ₁ = (modelInclusion k (q + 2) hpos).comp (β₀.comp Gρ) := by
    refine ContinuousMap.ext fun v => Subtype.ext (Prod.ext ?_ ?_)
    · change (κθ v).1 = (β₀ (G (ρ v))).1
      rw [hβ₀ _ (hnb (hρd v)).2.1.le, ← hu, (chartEquiv q).symm_apply_apply]
    · change (1 - ((1 : unitInterval) : ℝ)) • (κθ v).2 = 0
      rw [Set.Icc.coe_one, sub_self, zero_smul]
  have hκ01 : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) C κ₀ hκ₀C).homologyMap
        (q + 2) =
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) C κ₁ hκ₁C).homologyMap (q + 2) := by
    let K : ContinuousMap.Homotopy κ₀ κ₁ :=
      { toContinuousMap := H
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl }
    exact relative_eq_of_homotopy K (fun a v hv => hHC a v hv) hκ₀C hκ₁C (q + 2)
  have hγ1 : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) C κ₁ hκ₁C).homologyMap
        (q + 2) (localStandardClass (q + 2)) =
      δ • (Relative.inducedMap ℤ (modelSub k (q + 2) L.ε) C (ContinuousMap.id _)
        hsubC).homologyMap (q + 2) γ' := by
    have hcomp : MapsTo (β₀.comp Gρ) ({0}ᶜ : Set (Fin (q + 2) → ℝ))
        (punctured (q + 2) L.ε) := hβm.comp hGρp
    rw [WallSurgery.Odd.relativeMap_congr _ _ _ _ hβ1 hκ₁C (hinclC.comp hcomp),
      ← WallSurgery.Odd.relativeMap_comp _ _ _ (β₀.comp Gρ) (modelInclusion k (q + 2) hpos)
        hcomp hinclC,
      ← WallSurgery.Odd.relativeMap_comp _ _ _ Gρ β₀ hGρp hβm]
    have h1 : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) {0}ᶜ Gρ
        hGρp).homologyMap (q + 2) (localStandardClass (q + 2)) =
          δ • localStandardClass (q + 2) := by
      change punctureHomologyMap Gρ hGρp (q + 2) _ = _
      rw [punctureHomologyMap_eq_localDegree_smul, hdeg]
    rw [h1, map_zsmul, map_zsmul, ← hγ]
    refine congrArg (δ • ·) ?_
    rw [
      WallSurgery.Odd.relativeMap_comp _ _ _ (ContinuousMap.id _)
        (modelInclusion k (q + 2) hpos) hap hinclC,
      WallSurgery.Odd.relativeMap_comp _ _ _ (modelInclusion k (q + 2) hpos)
        (ContinuousMap.id _) hmi hsubC]
    exact WallSurgery.Odd.relativeMap_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _ _ _
  rw [WallSurgery.Odd.relativeMap_congr _ _ _ _ hlift hF₁m (hjC.comp hκ₀C),
    ← WallSurgery.Odd.relativeMap_comp _ _ _ κ₀ J hκ₀C hjC, hκ01, hγ1, map_zsmul]
  refine congrArg (δ • ·) ?_
  change _ = (Relative.inducedMap ℤ (sublevelPair p A S₃) (sublevelPair p W₁ S₃)
    (ContinuousMap.id _) (mapsTo_enlarge p hAW)).homologyMap (q + 2)
      ((Relative.inducedMap ℤ _ _ J hJA).homologyMap (q + 2) γ')
  rw [WallSurgery.Odd.relativeMap_comp _ _ _ (ContinuousMap.id _) J hsubC hjC,
    WallSurgery.Odd.relativeMap_comp _ _ _ J (ContinuousMap.id _) hJA (mapsTo_enlarge p hAW)]
  exact WallSurgery.Odd.relativeMap_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _ _ _

end Novikov.SmoothCobordism.Slide.Inverse
