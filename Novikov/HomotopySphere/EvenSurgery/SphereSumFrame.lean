module

public import Novikov.HomotopySphere.EvenSurgery.SphereSumData

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (CompactManifold HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)
open SmoothCobordism.Whitney (Ambient)
open SmoothCobordism.SphereSum (disc discPoint)
open Framed (HasFrame IsFrameOf normalProjection tangentPart)

universe u

local instance factFinrankDisc (m : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 3))) = m + 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {n m : ℕ}

theorem hasFrame_normal_prod_of_isParallelizable {j : ℕ}
    {V : CompactManifold.{u} (manifoldModel (n + 1))} (hV : IsParallelizable V)
    (D : NormalData n j (ManifoldInterior (manifoldModel (n + 1)) V))
    (hn : j + 1 + (j + 1) = n + 1) :
    HasFrame (EuclideanSpace ℝ (Fin (j + 2)))
      fun s => (D.normal s).prodMap (ContinuousLinearMap.id ℝ ℝ) := by
  have : Nonempty (HandleSphere (j + 2)) :=
    ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩⟩
  obtain ⟨T, hT⟩ := exists_tangentFrame hV D.ambient D.lift
  refine D.hasFrame_normal_prod (r := 0) hn ?_
  exact Framed.HasFrame.conj (ContinuousLinearEquiv.prodUnique ℝ _ (EuclideanSpace ℝ (Fin 0))).symm
    (ContinuousLinearEquiv.refl ℝ _) (fun s v => Prod.ext rfl (Subsingleton.elim _ _))
    (show HasFrame (EuclideanSpace ℝ (Fin (n + 1))) fun s => D.ambient.proj (D.lift s) from
      Framed.HasFrame.conj (ContinuousLinearEquiv.refl ℝ _)
        ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n + 1) => ℝ)) (fun _ _ => rfl) ⟨T, hT⟩)

def discLinear (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 3)) →L[ℝ] SmoothCobordism.SphereSum.Model (m + 2) (m + 1) :=
  (tailProjection (m + 2)).prod ((EuclideanSpace.proj (𝕜 := ℝ) 0).prod 0)

def discSphere (m : ℕ) (u : EuclideanSpace ℝ (Fin (m + 3))) :
    SmoothCobordism.SphereSum.Model (m + 2) (m + 1) :=
  discLinear m u + (0, 3, 0)

theorem contDiff_discSphere : ContDiff ℝ ∞ (discSphere m) :=
  (discLinear m).contDiff.add contDiff_const

theorem discSphere_apply (u : EuclideanSpace ℝ (Fin (m + 3))) :
    discSphere m u = (tailProjection (m + 2) u, u 0 + 3, 0) := by
  refine Prod.ext (add_zero _) (Prod.ext rfl ?_)
  exact add_zero 0

theorem discSphere_mem (s : HandleSphere (m + 3)) : discSphere m s.1 ∈ disc (m + 2) (m + 1) := by
  rw [discSphere_apply]
  refine ⟨rfl, le_of_eq ?_⟩
  change ‖tailProjection (m + 2) s.1‖ ^ 2 + (s.1 0 + 3 - 3) ^ 2 = 1
  rw [add_sub_cancel_right]
  exact sphere_coords (m + 2) s

theorem discSphere_chart (y : EuclideanSpace ℝ (Fin (m + 2))) (h1 : (-1 : ℝ) ^ 2 = 1) :
    discSphere m (chartPointSphere (-1) h1 y).1 = discPoint (m + 1) y := by
  have h : (‖y‖ ^ 2 + 1) ≠ 0 := by positivity
  have h' : (1 + ‖y‖ ^ 2) ≠ 0 := by positivity
  change discSphere m (chartVector (m + 2) (-1) y) = _
  rw [discSphere_apply, tail_chartVector, chartVector_zero]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change (2 * (‖y‖ ^ 2 + 1)⁻¹) • y = (2 / (1 + ‖y‖ ^ 2)) • y
    rw [add_comm (1 : ℝ), div_eq_mul_inv]
  · change -1 * (‖y‖ ^ 2 - 1) * (‖y‖ ^ 2 + 1)⁻¹ + 3 = 2 + 2 / (1 + ‖y‖ ^ 2)
    rw [add_comm (1 : ℝ) (‖y‖ ^ 2)]
    field_simp
    ring

def discFrameVector (m : ℕ) (u : EuclideanSpace ℝ (Fin (m + 3))) :
    EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] SmoothCobordism.SphereSum.Model (m + 2) (m + 1) :=
  (EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight (discLinear m u) +
    (ContinuousLinearMap.inr ℝ _ _).comp
      ((ContinuousLinearMap.inr ℝ _ _).comp (tailProjection (m + 1)))

theorem continuous_discFrameVector : Continuous (discFrameVector m) := by
  refine continuous_clm_apply.2 fun a => ?_
  change Continuous fun u => a 0 • discLinear m u + (0, 0, tailProjection (m + 1) a)
  exact ((discLinear m).continuous.const_smul (a 0)).add continuous_const

theorem eq_zero_of_discFrameVector_eq {u η : EuclideanSpace ℝ (Fin (m + 3))} (hu : ‖u‖ = 1)
    (hη : ⟪u, η⟫ = 0) {a : EuclideanSpace ℝ (Fin (m + 2))}
    (h : discFrameVector m u a = discLinear m η) : a = 0 := by
  have h1 : a 0 • tailProjection (m + 2) u + 0 = tailProjection (m + 2) η := (Prod.ext_iff.1 h).1
  have h2 : a 0 * u 0 + 0 = η 0 := (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1
  have h3 : a 0 • (0 : EuclideanSpace ℝ (Fin (m + 1))) + tailProjection (m + 1) a = 0 :=
    (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).2
  rw [add_zero] at h1 h2
  rw [smul_zero, zero_add] at h3
  have h4 : a 0 • u = η := by
    rw [← tail_add_pole (m + 2) (a 0 • u), ← tail_add_pole (m + 2) η, map_smul, h1,
      ← h2]
    rfl
  have h5 : a 0 = 0 := by
    rw [← h4, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one] at hη
    exact hη
  rw [← tail_add_pole (m + 1) a, h3, h5, map_zero, zero_smul, add_zero]

theorem hasFrame_normal_of_discChart {V : Type u} [TopologicalSpace V] [T2Space V]
    [SecondCountableTopology V] [ChartedSpace (Fin (n + 1) → ℝ) V]
    [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V] (A : Ambient (Fin (n + 1) → ℝ) V)
    (Θ : PartialDiffeomorph 𝓘(ℝ, SmoothCobordism.SphereSum.Model (m + 2) (m + 1))
      𝓘(ℝ, Fin (n + 1) → ℝ) (SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) V ∞)
    (hΘ : disc (m + 2) (m + 1) ⊆ Θ.source) {κ : ℝ} (hκ : 0 < κ)
    {H : C(HandleSphere (m + 3), V)} (hH : IsSphereImmersion n H)
    (hHΘ : ∀ s, H s = Θ (discSphere m (dilate κ hκ s).1))
    (hfr : HasFrame (EuclideanSpace ℝ (Fin (m + 3)))
      fun s => ((hH.normalData A).normal s).prodMap (ContinuousLinearMap.id ℝ ℝ)) :
    HasFrame (EuclideanSpace ℝ (Fin (m + 2))) (hH.normalData A).normal := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set D := hH.normalData A with hD
  set p : HandleSphere (m + 3) → SmoothCobordism.SphereSum.Model (m + 2) (m + 1) :=
    fun s => discSphere m (dilate κ hκ s).1 with hp
  set g : HandleSphere (m + 3) → EuclideanSpace ℝ (Fin (m + 3)) :=
    fun s => (dilate κ hκ s).1 with hg
  have hgs : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 3))) ∞ g :=
    (contMDiff_coe_sphere (m := ∞)).comp (contMDiff_dilate κ hκ)
  have hpc : Continuous p := contDiff_discSphere.continuous.comp hgs.continuous
  have hpS (s) : p s ∈ Θ.source := hΘ (discSphere_mem _)
  set G : SmoothCobordism.SphereSum.Model (m + 2) (m + 1) → EuclideanSpace ℝ (Fin D.ambient.N) :=
    D.ambient.e ∘ Θ with hG
  have hGs : ContDiffOn ℝ ∞ G Θ.source :=
    (D.ambient.contMDiff.comp_contMDiffOn Θ.contMDiffOn_toFun).contDiffOn
  set T : HandleSphere (m + 3) → SmoothCobordism.SphereSum.Model (m + 2) (m + 1) →L[ℝ]
      EuclideanSpace ℝ (Fin D.ambient.N) := fun s => fderiv ℝ G (p s) with hT
  have hTc : Continuous T :=
    (hGs.continuousOn_fderiv_of_isOpen Θ.open_source (mod_cast le_top)).comp_continuous hpc hpS
  set C : HandleSphere (m + 3) → EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin D.ambient.N) := fun s =>
    (D.normal s).comp ((T s).comp (discFrameVector m (g s))) with hC
  have hCc : Continuous C :=
    D.continuous_normal.clm_comp (hTc.clm_comp (continuous_discFrameVector.comp hgs.continuous))
  have hΘd (s) : HasMFDerivAt 𝓘(ℝ, SmoothCobordism.SphereSum.Model (m + 2) (m + 1))
      𝓘(ℝ, Fin (n + 1) → ℝ) Θ (p s)
      (mfderiv 𝓘(ℝ, SmoothCobordism.SphereSum.Model (m + 2) (m + 1))
        𝓘(ℝ, Fin (n + 1) → ℝ) Θ (p s)) :=
    ((Θ.contMDiffOn_toFun.contMDiffAt (Θ.open_source.mem_nhds (hpS s))).mdifferentiableAt
      hne).hasMFDerivAt
  have hlift (s) : Θ (p s) = D.lift s := (hHΘ s).symm
  have hTchain (s) (v : SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) : T s v =
      (show (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N) from
        mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) D.ambient.e
          (Θ (p s)))
        ((show SmoothCobordism.SphereSum.Model (m + 2) (m + 1) →L[ℝ] (Fin (n + 1) → ℝ) from
          mfderiv 𝓘(ℝ, SmoothCobordism.SphereSum.Model (m + 2) (m + 1))
            𝓘(ℝ, Fin (n + 1) → ℝ) Θ (p s)) v) := by
    have h := mfderiv_comp (p s) (D.ambient.contMDiff.mdifferentiableAt hne)
      (hΘd s).mdifferentiableAt
    exact (DFunLike.congr_fun mfderiv_eq_fderiv.symm v).trans (DFunLike.congr_fun h v)
  have hTinj (s) : Injective (T s) := by
    intro a b hab
    have hld := Θ.isLocalDiffeomorphAt _ _ _ (hpS s)
    rw [hTchain, hTchain] at hab
    exact (hld.mfderivToContinuousLinearEquiv hne).injective
      (D.ambient.injective_mfderiv (Θ (p s)) hab)
  have hmem (s) (v) : T s v ∈ D.ambient.tangent (D.lift s) := by
    rw [hTchain, ← hlift]
    exact ⟨_, rfl⟩
  have hCinj (s) : Injective (C s) := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    set v := discFrameVector m (g s) a with hv
    have h0 : D.normal s (T s v) = 0 := ha
    rw [D.normal_apply_of_mem s (hmem s v)] at h0
    set ξ := tangentPart (𝓡 (m + 1 + 1)) D.immersion s (T s v) with hξ
    have h1 := Framed.mfderiv_tangentPart (𝓡 (m + 1 + 1)) (j := D.immersion) s (T s v)
    rw [h0, sub_zero, ← hξ] at h1
    have himm : D.immersion = (G ∘ discSphere m) ∘ g :=
      funext fun t => congrArg D.ambient.e (hHΘ t)
    have hGd : HasMFDerivAt 𝓘(ℝ, SmoothCobordism.SphereSum.Model (m + 2) (m + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) G (p s) (T s) :=
      (((hGs.contDiffAt (Θ.open_source.mem_nhds (hpS s))).differentiableAt
        hne).hasFDerivAt).hasMFDerivAt
    have hLd : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 3)))
        𝓘(ℝ, SmoothCobordism.SphereSum.Model (m + 2) (m + 1)) (discSphere m) (g s)
        (discLinear m) :=
      ((discLinear m).hasFDerivAt.add_const _).hasMFDerivAt
    have hgd : HasMFDerivAt (𝓡 (m + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 3))) g s
        (mfderiv (𝓡 (m + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 3))) g s) :=
      ((hgs s).mdifferentiableAt hne).hasMFDerivAt
    set η : EuclideanSpace ℝ (Fin (m + 3)) :=
      (show EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 3)) from
        mfderiv (𝓡 (m + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 3))) g s) ξ with hη
    have h2 : T s (discLinear m η) = T s v := by
      have hcomp := (hGd.comp (g s) hLd).comp s hgd
      have h3 := DFunLike.congr_fun hcomp.mfderiv ξ
      rw [← himm] at h3
      exact h3.symm.trans h1
    have h4 : v = discLinear m η := (hTinj s h2).symm
    have horth : ⟪g s, η⟫ = 0 := by
      have hn : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (m + 3)) => ‖w‖ ^ 2)
          ((2 : ℕ) • innerSL ℝ (g s)) (g s) := (hasStrictFDerivAt_norm_sq (g s)).hasFDerivAt
      have hc := hn.hasMFDerivAt.comp s hgd
      have hconst : (fun w : EuclideanSpace ℝ (Fin (m + 3)) => ‖w‖ ^ 2) ∘ g =
          fun _ => (1 : ℝ) := funext fun t => by
        change ‖(dilate κ hκ t).1‖ ^ 2 = 1
        rw [norm_eq_of_mem_sphere, one_pow]
      rw [hconst] at hc
      have h5 := DFunLike.congr_fun (hc.mfderiv.symm.trans mfderiv_const) ξ
      change (2 : ℕ) • ⟪g s, η⟫ = (0 : ℝ) at h5
      rw [nsmul_eq_mul, Nat.cast_two] at h5
      exact (mul_eq_zero.1 h5).resolve_left two_ne_zero
    exact eq_zero_of_discFrameVector_eq (norm_eq_of_mem_sphere _) horth h4
  refine ⟨C, hCc, hCinj, fun s => ?_⟩
  obtain ⟨B, hB⟩ := hfr
  have hrank : finrank ℝ (LinearMap.range (D.normal s).toLinearMap) = m + 2 := by
    have h1 : LinearMap.range (B s).toLinearMap =
        (LinearMap.range (D.normal s).toLinearMap).prod ⊤ := by
      refine SetLike.coe_injective ((hB.range_eq s).trans ?_)
      rw [← LinearMap.range_id (R := ℝ) (M := ℝ), ← LinearMap.range_prodMap]
      rfl
    have h2 := LinearMap.finrank_range_of_inj (f := (B s).toLinearMap) (hB.injective s)
    rw [h1, finrank_euclideanSpace_fin,
      (Submodule.prodEquiv _ _).finrank_eq, finrank_prod, finrank_top, finrank_self] at h2
    omega
  have h1 : LinearMap.range (C s).toLinearMap = LinearMap.range (D.normal s).toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, rfl⟩
    · rw [hrank, LinearMap.finrank_range_of_inj (f := (C s).toLinearMap) (hCinj s),
        finrank_euclideanSpace_fin]
  exact congrArg SetLike.coe h1

end Novikov.HomotopySphere.EvenSurgery
