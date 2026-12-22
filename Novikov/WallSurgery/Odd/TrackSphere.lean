module

public import Novikov.WallSurgery.Odd.TrackDefs
public import Novikov.WallSurgery.Odd.FingerStraightGerm
public import Novikov.WallSurgery.Odd.PointDrag
public import Mathlib.Geometry.Manifold.Instances.Icc

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module OAI OAI.DifferentialTopology
open Novikov.SmoothCobordism (HandleSphere)
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

theorem contMDiff_transitionInterval :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞
      fun t : ℝ => projIcc (0 : ℝ) 1 zero_le_one (Real.smoothTransition t) := by
  refine contMDiffOn_univ.1 (contMDiffOn_projIcc.comp
    Real.smoothTransition.contDiff.contMDiff.contMDiffOn fun t _ => ?_)
  exact ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

theorem isPathConnected_compl_singleton_sphere {k : ℕ} (hk : 1 ≤ k) (p : HandleSphere (k + 1)) :
    IsPathConnected ({p}ᶜ : Set (HandleSphere (k + 1))) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set e := stereographic' k p with he
  have hs : e.source = {p}ᶜ := stereographic'_source p
  have ht : e.target = univ := stereographic'_target p
  have h : IsPathConnected (e.symm '' univ) := by
    have : Nontrivial (EuclideanSpace ℝ (Fin k)) := by
      have : 0 < finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
        rw [finrank_euclideanSpace_fin]
        omega
      exact nontrivial_of_finrank_pos this
    refine (isPathConnected_univ (X := EuclideanSpace ℝ (Fin k))).image' ?_
    rw [← ht]
    exact e.continuousOn_symm
  have e' : e.symm '' univ = ({p}ᶜ : Set (HandleSphere (k + 1))) := by
    rw [← ht, e.symm_image_target_eq_source, hs]
  rwa [e'] at h

theorem exists_sphereGerm {k : ℕ} (hk : 2 ≤ k)
    (x α : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1))
    (hx : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ x)
    (hα : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ α)
    (hxd : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) x 0))
    (hαd : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) α 0))
    (p : HandleSphere (k + 1)) (hxp : x 0 ≠ p) (hαp : α 0 ≠ p) :
    ∃ φ : ℝ → HandleSphere (k + 1) → HandleSphere (k + 1),
      ContMDiff (𝓘(ℝ).prod (𝓡 k)) (𝓡 k) ∞ (fun q : ℝ × HandleSphere (k + 1) => φ q.1 q.2) ∧
      (∀ t, IsLocalDiffeomorph (𝓡 k) (𝓡 k) ∞ (φ t)) ∧ (∀ t, Bijective (φ t)) ∧
      (∀ a, φ 0 a = a) ∧ (∀ᶠ a in 𝓝 p, ∀ t, φ t a = a) ∧
      ∃ L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
        ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin k)), φ 1 (x y) = α (L y) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set V : Set (HandleSphere (k + 1)) := {p}ᶜ with hV
  have hVo : IsOpen V := isOpen_compl_singleton
  have hVc : IsPathConnected V := isPathConnected_compl_singleton_sphere (by omega) p
  have hj : JoinedIn V (x 0) (α 0) := hVc.joinedIn _ hxp _ hαp
  obtain ⟨F₁, hF₁s, hF₁0, hF₁c, hF₁V, τ, hτ, -⟩ :=
    exists_isotopy_drag (EN := EuclideanSpace ℝ (Fin k)) hVo hj.somePath
      (by rintro _ ⟨s, rfl⟩; exact hj.somePath_mem s)
  have hF₁x : F₁.slice 1 (x 0) = α 0 := by
    rw [← hτ 1]
    exact τ.target
  have hsl : ∀ (F : Isotopy (HandleSphere (k + 1)) (HandleSphere (k + 1)))
      (_ : F.IsSmooth (DiffStructure.ofChartedSpace (𝓡 k) (HandleSphere (k + 1)))
        (DiffStructure.ofChartedSpace (𝓡 k) (HandleSphere (k + 1)))),
      (∀ t, ContMDiff (𝓡 k) (𝓡 k) ∞ (F.slice t)) ∧
      (∀ t, ContMDiff (𝓡 k) (𝓡 k) ∞ (F.slice t).symm) ∧
      ContMDiff ((𝓡∂ 1).prod (𝓡 k)) (𝓡 k) ∞
        fun q : I × HandleSphere (k + 1) => F.slice q.1 q.2 := fun F hF =>
    ⟨fun t => (F.contMDiff_slice hF t).1, fun t => (F.contMDiff_slice hF t).2,
      contMDiff_snd.comp (F.contMDiff_of_isSmooth hF).1⟩
  have hbij : ∀ {f g : HandleSphere (k + 1) → HandleSphere (k + 1)},
      ContMDiff (𝓡 k) (𝓡 k) ∞ f → ContMDiff (𝓡 k) (𝓡 k) ∞ g → (∀ a, g (f a) = a) →
      (∀ a, f (g a) = a) → IsLocalDiffeomorph (𝓡 k) (𝓡 k) ∞ f := by
    intro f g hf hg hl hr a
    let Φ : Diffeomorph (𝓡 k) (𝓡 k) (HandleSphere (k + 1)) (HandleSphere (k + 1)) ∞ :=
      { toFun := f
        invFun := g
        left_inv := hl
        right_inv := hr
        contMDiff_toFun := hf
        contMDiff_invFun := hg }
    exact Φ.isLocalDiffeomorph a
  obtain ⟨hs₁, hs₁', hJ₁⟩ := hsl F₁ hF₁s
  set j : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1) := fun y => F₁.slice 1 (x y) with hjdef
  have hjs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ j := (hs₁ 1).comp hx
  have hjd : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) j 0) := by
    have h := mfderiv_comp (0 : EuclideanSpace ℝ (Fin k))
      ((hs₁ 1).mdifferentiableAt (by simp) : MDifferentiableAt (𝓡 k) (𝓡 k) (F₁.slice 1) (x 0))
      (hx.mdifferentiableAt (by simp))
    intro a b hab
    have h₁ := DFunLike.congr_fun h a
    have h₂ := DFunLike.congr_fun h b
    refine hxd ((hbij (hs₁ 1) (hs₁' 1) (F₁.slice 1).symm_apply_apply
      (F₁.slice 1).apply_symm_apply (x 0)).mfderivToContinuousLinearEquiv (by simp)
      |>.injective ?_)
    exact h₁.symm.trans (hab.trans h₂)
  have hj0 : j 0 = α 0 := hF₁x
  let D (f : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1)) :
      EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) f 0
  have hDj : Injective (D j) := hjd
  have hDα : Injective (D α) := hαd
  set E : EuclideanSpace ℝ (Fin k) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearEquiv.ofInjectiveEndo (D j).toLinearMap hDj with hE
  set C₀ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    E.symm.toLinearMap ∘ₗ (D α).toLinearMap with hC₀
  have hC₀i : Injective C₀ := E.symm.injective.comp hDα
  have hC₀d : LinearMap.det C₀ ≠ 0 :=
    (LinearEquiv.ofInjectiveEndo C₀ hC₀i).isUnit_det'.ne_zero
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k),
      0 < LinearMap.det (C₀ ∘ₗ L.toLinearEquiv.toLinearMap) := by
    rcases lt_or_gt_of_ne hC₀d with h | h
    · set v : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single ⟨0, by omega⟩ 1 with hv
      have hv0 : v ≠ 0 := fun h => by
        have h' := congrArg norm h
        rw [hv, PiLp.norm_single, norm_one, norm_zero] at h'
        exact one_ne_zero h'
      refine ⟨(ℝ ∙ v)ᗮ.reflection, ?_⟩
      have hr : LinearMap.det ((ℝ ∙ v)ᗮ.reflection).toLinearEquiv.toLinearMap = -1 := by
        rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv0,
          pow_one]
      rw [LinearMap.det_comp, hr]
      linarith
    · refine ⟨LinearIsometryEquiv.refl ℝ _, ?_⟩
      have e : C₀ ∘ₗ (LinearIsometryEquiv.refl ℝ
          (EuclideanSpace ℝ (Fin k))).toLinearEquiv.toLinearMap = C₀ := LinearMap.ext fun _ => rfl
      rwa [e]
  set g : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1) := fun y => α (L y) with hg
  have hgs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) ∞ g :=
    hα.comp L.toContinuousLinearEquiv.contDiff.contMDiff
  have hg0 : g 0 = j 0 := by
    change α (L 0) = j 0
    rw [map_zero, hj0]
  set C : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearMap.toContinuousLinearMap (C₀ ∘ₗ L.toLinearEquiv.toLinearMap) with hC
  have hCd : 0 < C.det := hL
  have hgC : ∀ v, (show EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) g 0) v =
      (show EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) j 0) (C v) := by
    intro v
    have h₁ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
        𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (fun y => L y) 0 :=
      L.toContinuousLinearEquiv.differentiableAt.mdifferentiableAt
    have h₂ : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) α (L 0) :=
      hα.mdifferentiableAt (by simp)
    have h := mfderiv_comp (0 : EuclideanSpace ℝ (Fin k)) h₂ h₁
    have h' := DFunLike.congr_fun h v
    change D g v = D j (C v)
    have hf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
        (fun y => L y) 0 = (L.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin k) →L[ℝ]
          EuclideanSpace ℝ (Fin k)) := by
      rw [mfderiv_eq_fderiv]
      exact L.toContinuousLinearEquiv.fderiv
    have e₁ : D g v = D α (L v) := by
      refine h'.trans ?_
      rw [hf]
      change (show EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) (𝓡 k) α (L 0)) (L v) = D α (L v)
      rw [map_zero]
    rw [e₁]
    change D α (L v) = E (E.symm (D α (L v)))
    rw [E.apply_symm_apply]
  have hB : IsOpen V := hVo
  have hj0V : j 0 ∈ V := by
    rw [hj0]
    exact hαp
  obtain ⟨F₂', hF₂s, hF₂0, hF₂c, hF₂B, hF₂g⟩ := exists_germ_move
    (EM := EuclideanSpace ℝ (Fin k)) (V := EuclideanSpace ℝ (Fin k)) rfl (j := j) (g := g)
    (Eventually.of_forall fun y => hjs.contMDiffAt) (Eventually.of_forall fun y => hgs.contMDiffAt)
    hjd hg0 C hCd hgC hB hj0V
  obtain ⟨hs₂, hs₂', hJ₂⟩ := hsl F₂' hF₂s
  set π : ℝ → I := fun t => projIcc (0 : ℝ) 1 zero_le_one (Real.smoothTransition t) with hπ
  have hπ0 : π 0 = 0 := by
    rw [hπ]
    dsimp only
    rw [Real.smoothTransition.zero_of_nonpos le_rfl, projIcc_left]
    rfl
  have hπ1 : π 1 = 1 := by
    rw [hπ]
    dsimp only
    rw [Real.smoothTransition.one_of_one_le le_rfl, projIcc_right]
    rfl
  set φ : ℝ → HandleSphere (k + 1) → HandleSphere (k + 1) :=
    fun t a => F₂'.slice (π t) (F₁.slice (π t) a) with hφ
  have hπs : ContMDiff (𝓘(ℝ).prod (𝓡 k)) ((𝓡∂ 1).prod (𝓡 k)) ∞
      fun q : ℝ × HandleSphere (k + 1) => (π q.1, q.2) :=
    (contMDiff_transitionInterval.comp contMDiff_fst).prodMk contMDiff_snd
  have h₁s : ContMDiff (𝓘(ℝ).prod (𝓡 k)) (𝓡 k) ∞
      fun q : ℝ × HandleSphere (k + 1) => F₁.slice (π q.1) q.2 := hJ₁.comp hπs
  have hφs : ContMDiff (𝓘(ℝ).prod (𝓡 k)) (𝓡 k) ∞
      fun q : ℝ × HandleSphere (k + 1) => φ q.1 q.2 :=
    hJ₂.comp ((contMDiff_transitionInterval.comp contMDiff_fst).prodMk h₁s)
  have hfix : ∀ (F : Isotopy (HandleSphere (k + 1)) (HandleSphere (k + 1)))
      (_ : F.slice 0 = Homeomorph.refl _) (a : HandleSphere (k + 1)), a ∉ F.support →
      ∀ t, F.slice t a = a := by
    intro F hF0 a ha t
    by_contra hne
    refine ha (subset_closure ⟨t, ?_⟩)
    rw [hF0]
    exact hne
  refine ⟨φ, hφs, fun t => ?_, fun t => ?_, fun a => ?_, ?_, L, ?_⟩
  · exact hbij ((hs₂ (π t)).comp (hs₁ (π t))) ((hs₁' (π t)).comp (hs₂' (π t)))
      (fun a => by
        change (F₁.slice (π t)).symm ((F₂'.slice (π t)).symm (F₂'.slice (π t)
          (F₁.slice (π t) a))) = a
        rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply])
      (fun a => by
        change F₂'.slice (π t) (F₁.slice (π t) ((F₁.slice (π t)).symm
          ((F₂'.slice (π t)).symm a))) = a
        rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])
  · exact (F₂'.slice (π t)).bijective.comp (F₁.slice (π t)).bijective
  · change F₂'.slice (π 0) (F₁.slice (π 0) a) = a
    rw [hπ0, hF₁0, hF₂0]
    rfl
  · have h₁ : p ∉ F₁.support := fun h => hF₁V h rfl
    have h₂ : p ∉ F₂'.support := fun h => hF₂B h rfl
    filter_upwards [hF₁c.isClosed.isOpen_compl.mem_nhds h₁,
      hF₂c.isClosed.isOpen_compl.mem_nhds h₂] with a ha₁ ha₂ t
    change F₂'.slice (π t) (F₁.slice (π t) a) = a
    rw [hfix F₁ hF₁0 a ha₁, hfix F₂' hF₂0 a ha₂]
  · filter_upwards [hF₂g] with y hy
    change F₂'.slice (π 1) (F₁.slice (π 1) (x y)) = α (L y)
    rw [hπ1]
    exact hy

end Novikov.WallSurgery.Odd
