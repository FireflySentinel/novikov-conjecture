module

public import Novikov.SmoothCobordism.Slide.InverseSphere
public import Novikov.SmoothCobordism.Slide.LocalDegree

@[expose] public section

noncomputable section

open Set Function Filter Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.HandleSlide

open Slide Slide.Inverse Whitney

variable {q : ℕ}

theorem sphere_map_eq_local
    (o : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)))
    (z : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2))
    (hz : ∀ y, pointRestriction q y z = (o.sign y : ℤ) • chartClass q y)
    (F : C(HandleSphere (q + 3), HandleSphere (q + 3))) (y₀ ξ₀ : HandleSphere (q + 3))
    (hF : ∀ θ, F θ = ξ₀ ↔ θ = y₀) (χ : C(Fin (q + 2) → ℝ, HandleSphere (q + 3))) (hχ0 : χ 0 = y₀)
    (hχm : MapsTo χ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) ({y₀}ᶜ : Set (HandleSphere (q + 3))))
    (hχc : (Relative.inducedMap ℤ _ _ χ hχm).homologyMap (q + 2) (localStandardClass (q + 2)) =
      chartClass q y₀)
    (hFχ : MapsTo (F.comp χ) ({0}ᶜ : Set (Fin (q + 2) → ℝ)) ({ξ₀}ᶜ : Set (HandleSphere (q + 3)))) :
    (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) ({ξ₀}ᶜ : Set (HandleSphere (q + 3))) F
        (mapsTo_empty _ _)).homologyMap (q + 2) z =
      (o.sign y₀ : ℤ) • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ))
        ({ξ₀}ᶜ : Set (HandleSphere (q + 3))) (F.comp χ) hFχ).homologyMap (q + 2)
          (localStandardClass (q + 2)) := by
  have h := inducedMap_eq_sum_local (n := q + 1) (S := HandleSphere (q + 3))
    (fun y => ⟨⟨sphereChart q y, isOpenEmbedding_sphereChart q y⟩, 0, sphereChart_zero q y⟩)
    F ({ξ₀}ᶜ : Set (HandleSphere (q + 3))) {y₀}
    (fun θ hθ e => hθ (Finset.mem_coe.2 (Finset.mem_singleton.2 ((hF θ).1 e)))) z (fun _ => χ)
    (fun x hx => hχ0.trans (Finset.mem_singleton.1 hx).symm)
    (fun x _ v hv => by
      by_contra h0
      exact hχm h0 (Finset.mem_singleton.1 hv))
    (fun x hx => by
      obtain rfl := Finset.mem_singleton.1 hx
      exact hχm)
    (fun _ => (o.sign y₀ : ℤ))
    (fun x hx => by
      obtain rfl := Finset.mem_singleton.1 hx
      rw [hχc]
      exact hz x)
    (fun _ _ => hFχ)
  rw [Finset.sum_const, Finset.card_attach, Finset.card_singleton, one_smul] at h
  exact h

theorem sphere_cycleClass_map_eq
    (o o' : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3)))
    (z z' : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2))
    (hz : ∀ y, pointRestriction q y z = (o.sign y : ℤ) • chartClass q y)
    (hz' : ∀ y, pointRestriction q y z' = (o'.sign y : ℤ) • chartClass q y)
    (Q ψ H : C(HandleSphere (q + 3), HandleSphere (q + 3))) (θ₀ h₀ ξ₀ : HandleSphere (q + 3))
    (hQ : ∀ θ, Q θ = ξ₀ ↔ θ = θ₀) (hψ : ∀ θ, ψ θ = ξ₀ ↔ θ = h₀)
    (hH : ∀ᶠ θ in 𝓝 θ₀, ContMDiffAt (𝓡 (q + 2)) (𝓡 (q + 2)) ∞ H θ)
    (hHd : (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) from
      mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) H θ₀).det ≠ 0)
    (hH0 : H θ₀ = h₀) (hQH : ∀ᶠ θ in 𝓝 θ₀, Q θ = ψ (H θ))
    (hsgn : (o.sign θ₀ : ℤ) * (SignType.sign (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin (q + 2)) from
        mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) H θ₀).det : ℤ) * (o'.sign h₀ : ℤ) = 1) :
    (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set (HandleSphere (q + 3))) Q
        (mapsTo_empty _ _)).homologyMap (q + 2) z =
      (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set (HandleSphere (q + 3))) ψ
        (mapsTo_empty _ _)).homologyMap (q + 2) z' := by
  refine (bijective_pointRestriction q ξ₀).1 ?_
  have hpoint : ∀ (F : C(HandleSphere (q + 3), HandleSphere (q + 3)))
      (w : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2)),
      pointRestriction q ξ₀ ((Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3)))
          (∅ : Set (HandleSphere (q + 3))) F (mapsTo_empty _ _)).homologyMap (q + 2) w) =
        (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3)))
          ({ξ₀}ᶜ : Set (HandleSphere (q + 3))) F (mapsTo_empty _ _)).homologyMap (q + 2) w :=
    fun F w => WallSurgery.Odd.relativeMap_comp (∅ : Set (HandleSphere (q + 3)))
      (∅ : Set (HandleSphere (q + 3))) ({ξ₀}ᶜ : Set (HandleSphere (q + 3))) F (ContinuousMap.id _)
      (mapsTo_empty _ _) (mapsTo_id_empty q ξ₀) (q + 2) w
  rw [hpoint, hpoint]
  have hcont : ContinuousAt H θ₀ := hH.self_of_nhds.continuousAt
  have hθ : ∀ᶠ θ in 𝓝 θ₀, ContinuousAt H θ ∧
      H θ ∈ (chartAt (EuclideanSpace ℝ (Fin (q + 2))) h₀).source ∧ Q θ = ψ (H θ) := by
    refine (hH.mono fun θ h => h.continuousAt).and (Filter.Eventually.and ?_ hQH)
    refine hcont.preimage_mem_nhds ?_
    rw [hH0]
    exact (chartAt _ h₀).open_source.mem_nhds (mem_chart_source _ h₀)
  have hv : ∀ᶠ v in 𝓝 (0 : Fin (q + 2) → ℝ), ContinuousAt H (sphereChart q θ₀ v) ∧
      H (sphereChart q θ₀ v) ∈ (chartAt (EuclideanSpace ℝ (Fin (q + 2))) h₀).source ∧
      Q (sphereChart q θ₀ v) = ψ (H (sphereChart q θ₀ v)) :=
    (sphereChart q θ₀).continuous.continuousAt.eventually (by rwa [sphereChart_zero])
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hv
  have hr : 0 < δ / 2 := half_pos hδ
  set ρ := ballRetraction (q + 2) (δ / 2) hr with hρ
  have hρb := fun v => hb (y := ρ v) (by
    rw [dist_zero_right]
    exact (norm_ballRetraction_le hr v).trans_lt (half_lt_self hδ))
  have hρ0 : ρ 0 = 0 := ballRetraction_of_norm_le hr (by rw [norm_zero]; exact hr.le)
  have hρm := punctureMap_ballRetraction (q + 2) (δ / 2) hr
  set G : (Fin (q + 2) → ℝ) → (Fin (q + 2) → ℝ) := fun v =>
    chartEquiv q (chartAt (EuclideanSpace ℝ (Fin (q + 2))) h₀ (H (sphereChart q θ₀ v))) with hG
  have hG0 : G 0 = 0 := by
    change chartEquiv q (chartAt (EuclideanSpace ℝ (Fin (q + 2))) h₀ (H (sphereChart q θ₀ 0))) = 0
    rw [sphereChart_zero, hH0, chartAt_self_sphere, map_zero]
  have hHρ : ∀ v, ContinuousAt (fun v => H (sphereChart q θ₀ (ρ v))) v := fun v =>
    ContinuousAt.comp (f := fun v => sphereChart q θ₀ (ρ v)) (g := H) (hρb v).1
      ((sphereChart q θ₀).continuous.comp ρ.continuous).continuousAt
  let Gρ : C(Fin (q + 2) → ℝ, Fin (q + 2) → ℝ) := ⟨fun v => G (ρ v),
    continuous_iff_continuousAt.2 fun v => (chartEquiv q).continuous.continuousAt.comp
      (ContinuousAt.comp (f := fun v => H (sphereChart q θ₀ (ρ v)))
        (g := chartAt (EuclideanSpace ℝ (Fin (q + 2))) h₀)
        ((chartAt (EuclideanSpace ℝ (Fin (q + 2))) h₀).continuousAt (hρb v).2.1) (hHρ v))⟩
  have hGρp : PunctureMap Gρ := by
    intro v hv h0
    have h1 : chartAt (EuclideanSpace ℝ (Fin (q + 2))) h₀ (H (sphereChart q θ₀ (ρ v))) =
        chartAt (EuclideanSpace ℝ (Fin (q + 2))) h₀ h₀ := by
      rw [chartAt_self_sphere]
      exact (chartEquiv q).map_eq_zero_iff.1 h0
    have h2 : H (sphereChart q θ₀ (ρ v)) = h₀ :=
      (chartAt (EuclideanSpace ℝ (Fin (q + 2))) h₀).injOn (hρb v).2.1 (mem_chart_source _ h₀) h1
    have h3 : Q (sphereChart q θ₀ (ρ v)) = ξ₀ := by
      rw [(hρb v).2.2, h2]
      exact (hψ h₀).2 rfl
    exact hρm hv ((isOpenEmbedding_sphereChart q θ₀).injective
      (((hQ _).1 h3).trans (sphereChart_zero q θ₀).symm))
  set D : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) :=
    mfderiv (𝓡 (q + 2)) (𝓡 (q + 2)) H θ₀ with hD
  set L : (Fin (q + 2) → ℝ) →L[ℝ] (Fin (q + 2) → ℝ) :=
    (chartEquiv q : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] (Fin (q + 2) → ℝ)).comp
      (D.comp ((chartEquiv q).symm : (Fin (q + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2))))
    with hL
  have hLD : L.det = D.det :=
    LinearMap.det_conj D.toLinearMap (chartEquiv q).toLinearEquiv
  have hK : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (q + 2)) =>
      chartAt (EuclideanSpace ℝ (Fin (q + 2))) h₀
        (H ((chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀).symm v))) D 0 := by
    have h₁ := (hH.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt.2
    have h₂ : extChartAt (𝓡 (q + 2)) θ₀ θ₀ = 0 := by
      simp [chartAt_self_sphere]
    rw [h₂, ModelWithCorners.range_eq_univ] at h₁
    rw [← hH0]
    exact h₁.hasFDerivAt Filter.univ_mem
  have hGd : HasFDerivAt G L 0 := by
    have h₁ : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (q + 2)) =>
        chartAt (EuclideanSpace ℝ (Fin (q + 2))) h₀
          (H ((chartAt (EuclideanSpace ℝ (Fin (q + 2))) θ₀).symm v))) D ((chartEquiv q).symm 0) := by
      rwa [map_zero]
    exact (chartEquiv q).hasFDerivAt.comp 0 (h₁.comp 0 (chartEquiv q).symm.hasFDerivAt)
  have hdeg : localDegree Gρ hGρp = (SignType.sign D.det : ℤ) := by
    rw [← hLD]
    refine localDegree_eq_sign_det Gρ hGρp ?_ L ?_ (hLD ▸ hHd)
    · change G (ρ 0) = 0
      rw [hρ0, hG0]
    · refine hGd.congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : Fin (q + 2) → ℝ) hr] with v hv
      change G (ρ v) = G v
      rw [show ρ v = v from ballRetraction_of_norm_le hr (by rwa [← dist_zero_right])]
  have hχm : MapsTo ((sphereChart q θ₀).comp ρ) ({0}ᶜ : Set (Fin (q + 2) → ℝ))
      ({θ₀}ᶜ : Set (HandleSphere (q + 3))) := (mapsTo_sphereChart q θ₀).comp hρm
  have hχc : (Relative.inducedMap ℤ _ _ ((sphereChart q θ₀).comp ρ) hχm).homologyMap (q + 2)
      (localStandardClass (q + 2)) = chartClass q θ₀ := by
    refine (WallSurgery.Odd.relativeMap_comp ({0}ᶜ : Set (Fin (q + 2) → ℝ)) {0}ᶜ
      ({θ₀}ᶜ : Set (HandleSphere (q + 3))) ρ (sphereChart q θ₀) hρm (mapsTo_sphereChart q θ₀)
      (q + 2) _).symm.trans ?_
    have h1 : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) {0}ᶜ ρ hρm).homologyMap (q + 2)
        (localStandardClass (q + 2)) = localStandardClass (q + 2) := by
      change punctureHomologyMap ρ hρm (q + 2) _ = _
      rw [punctureHomologyMap_eq_localDegree_smul, localDegree_ballRetraction, one_smul]
    rw [h1]
    rfl
  have hQm : MapsTo (Q.comp ((sphereChart q θ₀).comp ρ)) ({0}ᶜ : Set (Fin (q + 2) → ℝ))
      ({ξ₀}ᶜ : Set (HandleSphere (q + 3))) := fun v hv e => hχm hv ((hQ _).1 e)
  have hψm : MapsTo (ψ.comp (sphereChart q h₀)) ({0}ᶜ : Set (Fin (q + 2) → ℝ))
      ({ξ₀}ᶜ : Set (HandleSphere (q + 3))) := fun v hv e =>
    mapsTo_sphereChart q h₀ hv ((hψ _).1 e)
  rw [sphere_map_eq_local o z hz Q θ₀ ξ₀ hQ ((sphereChart q θ₀).comp ρ)
      (by change sphereChart q θ₀ (ρ 0) = θ₀; rw [hρ0, sphereChart_zero]) hχm hχc hQm,
    sphere_map_eq_local o' z' hz' ψ h₀ ξ₀ hψ (sphereChart q h₀) (sphereChart_zero q h₀)
      (mapsTo_sphereChart q h₀) rfl hψm]
  have hfac : Q.comp ((sphereChart q θ₀).comp ρ) = (ψ.comp (sphereChart q h₀)).comp Gρ := by
    refine ContinuousMap.ext fun v => ?_
    change Q (sphereChart q θ₀ (ρ v)) = ψ (sphereChart q h₀ (chartEquiv q
      (chartAt (EuclideanSpace ℝ (Fin (q + 2))) h₀ (H (sphereChart q θ₀ (ρ v))))))
    rw [sphereChart_chartEquiv q (hρb v).2.1, (hρb v).2.2]
  have hmain : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ))
        ({ξ₀}ᶜ : Set (HandleSphere (q + 3))) (Q.comp ((sphereChart q θ₀).comp ρ)) hQm).homologyMap
          (q + 2) (localStandardClass (q + 2)) =
      (SignType.sign D.det : ℤ) • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ))
        ({ξ₀}ᶜ : Set (HandleSphere (q + 3))) (ψ.comp (sphereChart q h₀)) hψm).homologyMap (q + 2)
          (localStandardClass (q + 2)) := by
    rw [WallSurgery.Odd.relativeMap_congr _ _ _ _ hfac hQm (hψm.comp hGρp),
      ← WallSurgery.Odd.relativeMap_comp _ _ _ Gρ (ψ.comp (sphereChart q h₀)) hGρp hψm]
    have h1 : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) {0}ᶜ Gρ hGρp).homologyMap
        (q + 2) (localStandardClass (q + 2)) =
          (SignType.sign D.det : ℤ) • localStandardClass (q + 2) := by
      change punctureHomologyMap Gρ hGρp (q + 2) _ = _
      rw [punctureHomologyMap_eq_localDegree_smul, hdeg]
    rw [h1, map_zsmul]
  rw [hmain, smul_smul]
  have hsq : (o'.sign h₀ : ℤ) * (o'.sign h₀ : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hprod : (o.sign θ₀ : ℤ) * (SignType.sign D.det : ℤ) = (o'.sign h₀ : ℤ) := by
    calc (o.sign θ₀ : ℤ) * (SignType.sign D.det : ℤ)
        = (o.sign θ₀ : ℤ) * (SignType.sign D.det : ℤ) *
            ((o'.sign h₀ : ℤ) * (o'.sign h₀ : ℤ)) := by rw [hsq, mul_one]
      _ = (o.sign θ₀ : ℤ) * (SignType.sign D.det : ℤ) * (o'.sign h₀ : ℤ) * (o'.sign h₀ : ℤ) :=
          by ring
      _ = (o'.sign h₀ : ℤ) := by rw [hsgn, one_mul]
  rw [hprod]

end Novikov.SmoothCobordism.HandleSlide
