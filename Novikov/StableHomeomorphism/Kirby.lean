module

public import Novikov.StableHomeomorphism.CoverAndCap
public import Novikov.StableHomeomorphism.HomotopyTorus
public import Novikov.StableHomeomorphism.SmoothGerm
public import Novikov.StableHomeomorphism.TorusHomeomorphism

@[expose] public section

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Novikov

theorem mem_stableOrReflected_of_six_le (m : ℕ) (hm : 6 ≤ m + 1)
    (g : (Fin (m + 1) → ℝ) ≃ₜ (Fin (m + 1) → ℝ)) :
    g ∈ stableOrReflectedHomeomorphs (m + 1) := by
  obtain ⟨η, hη, α, hα, hαp, hαinj⟩ := exists_puncturedTorus_immersion m
  have hαloc : ∀ x, NearInteger η x →
      ∃ e : OpenPartialHomeomorph (Fin (m + 1) → ℝ) (Fin (m + 1) → ℝ),
        x ∈ e.source ∧ ⇑e = g ∘ α := by
    intro x hx
    set L := fderiv ℝ α x with hL
    let Le : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
      (LinearEquiv.ofInjectiveEndo (L : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))
        (hαinj x hx)).toContinuousLinearEquiv
    have hs : HasStrictFDerivAt α (Le : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) x :=
      hα.contDiffAt.hasStrictFDerivAt (by simp)
    refine ⟨(hs.toOpenPartialHomeomorph α).trans g.toOpenPartialHomeomorph,
      ⟨hs.mem_toOpenPartialHomeomorph_source, mem_univ _⟩, ?_⟩
    funext y
    rfl
  obtain ⟨k, hk, τ, _, _, _, h, e, he, ⟨t₀, ht₀⟩, hex⟩ :=
    exists_smooth_torus_of_puncturedTorus (m + 1) hm η hη (g ∘ α)
      (fun x j => congrArg g (hαp x j)) hαloc
  obtain ⟨μ, hμ, ⟨Φ⟩⟩ := exists_diffeomorph_torus_cover (m + 1) hm τ h
  have hpl : IsLocalHomeomorph
      (Function.Pullback.fst : Function.Pullback h (torusCovering (m + 1) μ) → τ) :=
    isLocalHomeomorph_pullback_fst (f := ⇑h) h.continuous (isLocalHomeomorph_torusCovering _ hμ)
  let csP := pullbackChartedSpace (H := Fin (m + 1) → ℝ) hpl
  have : IsManifold 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ (Function.Pullback h (torusCovering (m + 1) μ)) := by
    have := hasGroupoid_pullback hpl (contDiffGroupoid ∞ 𝓘(ℝ, Fin (m + 1) → ℝ))
    exact IsManifold.mk' _ _ _
  let q : Function.Pullback h (torusCovering (m + 1) μ) ≃ₜ UnitAddTorus (Fin (m + 1)) :=
    { toFun := fun z => z.snd
      invFun := fun x => ⟨(h.symm (torusCovering (m + 1) μ x), x), h.apply_symm_apply _⟩
      left_inv := fun z => Subtype.ext (Prod.ext (h.symm_apply_eq.mpr z.2.symm) rfl)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun :=
        ((h.symm.continuous.comp
          (isLocalHomeomorph_torusCovering (m + 1) hμ).continuous).prodMk
            continuous_id).subtype_mk _ }
  set k' : UnitAddTorus (Fin (m + 1)) ≃ₜ UnitAddTorus (Fin (m + 1)) :=
    Φ.toHomeomorph.trans q with hk'
  obtain ⟨K, hK, hKk⟩ := exists_stableOrReflected_torusProjection_lift k'
  have hcov : Surjective (torusCovering (m + 1) μ) := by
    intro u
    have h1 : Surjective fun a : UnitAddCircle => μ • a := by
      intro a
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective a
      refine ⟨((r / μ : ℝ) : UnitAddCircle), ?_⟩
      change μ • ((r / μ : ℝ) : UnitAddCircle) = (r : UnitAddCircle)
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hμ)]
    choose a ha using fun i => h1 (u i)
    exact ⟨a, funext ha⟩
  obtain ⟨x₁, hx₁⟩ := hcov (h t₀)
  set z₀ : Function.Pullback h (torusCovering (m + 1) μ) := ⟨(t₀, x₁), hx₁.symm⟩ with hz₀
  set c' := (localSheet hpl z₀).trans e with hc'
  have hc'm : c' ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (Function.Pullback h (torusCovering (m + 1) μ)) :=
    mem_maximalAtlas_pullback hpl _ he z₀
  have hz₀c : z₀ ∈ c'.source := by
    refine ⟨mem_localSheet_source hpl z₀, ?_⟩
    change localSheet hpl z₀ z₀ ∈ e.source
    rw [localSheet_coe]
    exact ht₀
  set c := chartAt (Fin (m + 1) → ℝ) (Φ.symm z₀) with hc
  have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (UnitAddTorus (Fin (m + 1))) := IsManifold.chart_mem_maximalAtlas _
  set w₀ := c (Φ.symm z₀) with hw₀
  have hw₀c : c.symm w₀ = Φ.symm z₀ := c.left_inv (mem_chart_source _ _)
  set U₁ : Set (Fin (m + 1) → ℝ) := c.target ∩ c.symm ⁻¹' (Φ ⁻¹' c'.source) with hU₁
  have hU₁o : IsOpen U₁ :=
    c.isOpen_inter_preimage_symm (c'.open_source.preimage Φ.continuous)
  have hw₀U : w₀ ∈ U₁ := by
    refine ⟨c.map_source (mem_chart_source _ _), ?_⟩
    rw [mem_preimage, mem_preimage, hw₀c, Φ.apply_symm_apply]
    exact hz₀c
  set T : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun w => c' (Φ (c.symm w)) with hT
  have hTs : ContDiffOn ℝ ∞ T U₁ := by
    refine contMDiffOn_iff_contDiffOn.mp ?_
    refine (contMDiffOn_of_mem_maximalAtlas hc'm).comp (Φ.contMDiff.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hcm).mono inter_subset_left)) fun w hw => hw.2
  set V₁ : Set (Fin (m + 1) → ℝ) := c'.target ∩ c'.symm ⁻¹' (Φ.symm ⁻¹' c.source) with hV₁
  have hV₁o : IsOpen V₁ :=
    c'.isOpen_inter_preimage_symm (c.open_source.preimage Φ.symm.continuous)
  set S : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun v => c (Φ.symm (c'.symm v)) with hS
  have hSs : ContDiffOn ℝ ∞ S V₁ := by
    refine contMDiffOn_iff_contDiffOn.mp ?_
    refine (contMDiffOn_of_mem_maximalAtlas hcm).comp (Φ.symm.contMDiff.comp_contMDiffOn
      ((contMDiffOn_symm_of_mem_maximalAtlas hc'm).mono inter_subset_left)) fun v hv => hv.2
  have hTw₀ : T w₀ ∈ V₁ := by
    have h1 : T w₀ = c' z₀ := by
      change c' (Φ (c.symm w₀)) = c' z₀
      rw [hw₀c, Φ.apply_symm_apply]
    rw [h1]
    refine ⟨c'.map_source hz₀c, ?_⟩
    rw [mem_preimage, mem_preimage, c'.left_inv hz₀c]
    exact mem_chart_source _ _
  have hST : (S ∘ T) =ᶠ[𝓝 w₀] id := by
    filter_upwards [hU₁o.mem_nhds hw₀U] with w hw
    change c (Φ.symm (c'.symm (c' (Φ (c.symm w))))) = w
    rw [c'.left_inv hw.2, Φ.symm_apply_apply, c.right_inv hw.1]
  have hTinj : Injective (fderiv ℝ T w₀) := by
    have h1 : HasFDerivAt T (fderiv ℝ T w₀) w₀ :=
      ((hTs.contDiffAt (hU₁o.mem_nhds hw₀U)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt S (fderiv ℝ S (T w₀)) (T w₀) :=
      ((hSs.contDiffAt (hV₁o.mem_nhds hTw₀)).differentiableAt (by simp)).hasFDerivAt
    have h3 := ((h2.comp w₀ h1).congr_of_eventuallyEq hST.symm).unique (hasFDerivAt_id w₀)
    intro a b hab
    have h4 := DFunLike.congr_fun h3 a
    have h5 := DFunLike.congr_fun h3 b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h4 h5
    rw [← h4, ← h5, hab]
  have hTv : ∀ w ∈ U₁, NearInteger η (((k : ℝ) * μ) • K w) ∧
      T w = g (α (((k : ℝ) * μ) • K w)) := by
    intro w hw
    have h1 : c.symm w = torusProjection (m + 1) w := rfl
    set z := Φ (c.symm w) with hz
    have h2 : localSheet hpl z₀ z = z.fst := congrFun (localSheet_coe hpl z₀) z
    have h3 : z.fst ∈ e.source := by
      have h4 : localSheet hpl z₀ z ∈ e.source := hw.2.2
      rwa [h2] at h4
    have h5 : torusProjection (m + 1) ((μ : ℝ) • K w) = h z.fst := by
      have h6 : z.snd = torusProjection (m + 1) (K w) := by
        rw [hKk, ← h1]
        rfl
      refine Eq.trans ?_ z.2.symm
      change _ = torusCovering (m + 1) μ z.snd
      rw [h6]
      funext i
      change (((μ : ℝ) * K w i : ℝ) : UnitAddCircle) = μ • ((K w i : ℝ) : UnitAddCircle)
      rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    have h7 := hex z.fst h3 _ h5
    rw [smul_smul] at h7
    refine ⟨h7.1, ?_⟩
    change e (localSheet hpl z₀ z) = _
    rw [h2]
    exact h7.2
  obtain ⟨A, hA, U, hUs, hUo, hw₀U', hTA⟩ :=
    exists_stableOrReflected_eqOn_of_contDiffOn hTs hU₁o hw₀U hTinj
  set α' : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun v => α (((k : ℝ) * μ) • v) with hα'
  have hα's : ContDiff ℝ ∞ α' := hα.comp (contDiff_const_smul _)
  have hα'inj : Injective (fderiv ℝ α' (K w₀)) := by
    have h1 := (hTv w₀ hw₀U).1
    have h3 : HasFDerivAt (fun v : Fin (m + 1) → ℝ => ((k : ℝ) * μ) • v)
        (((k : ℝ) * μ) • ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ)) (K w₀) :=
      (hasFDerivAt_id (K w₀)).const_smul ((k : ℝ) * μ)
    have h2 : HasFDerivAt α' ((fderiv ℝ α (((k : ℝ) * μ) • K w₀)).comp
        (((k : ℝ) * μ) • ContinuousLinearMap.id ℝ (Fin (m + 1) → ℝ))) (K w₀) :=
      (hα.differentiable (by simp) _).hasFDerivAt.comp (K w₀) h3
    rw [h2.fderiv]
    refine (hαinj _ h1).comp ?_
    have h4 : (k : ℝ) * μ ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hk) (Nat.cast_ne_zero.mpr hμ)
    exact smul_right_injective (Fin (m + 1) → ℝ) h4
  obtain ⟨B, hB, V, -, hVo, hKw₀V, hαB⟩ :=
    exists_stableOrReflected_eqOn_of_contDiffOn hα's.contDiffOn isOpen_univ (mem_univ (K w₀))
      hα'inj
  have hsub : ∀ h : (Fin (m + 1) → ℝ) ≃ₜ (Fin (m + 1) → ℝ),
      h ∈ somewhereIdentityHomeomorphs (Fin (m + 1) → ℝ) →
      h ∈ stableOrReflectedHomeomorphs (m + 1) := fun h hh =>
    (le_sup_left : stableHomeomorphs (Fin (m + 1) → ℝ) ≤ stableOrReflectedHomeomorphs (m + 1))
      (Subgroup.subset_closure hh)
  set W : Set (Fin (m + 1) → ℝ) := U ∩ K ⁻¹' V with hW
  have hWo : IsOpen W := hUo.inter (hVo.preimage K.continuous)
  refine mem_of_eqOn_of_somewhereIdentity_subset hsub (mul_mem hA (mul_mem (inv_mem hK)
    (inv_mem hB))) (B.isOpenMap _ (K.isOpenMap _ hWo))
    ((Set.Nonempty.image K (show W.Nonempty from ⟨w₀, hw₀U', hKw₀V⟩)).image B) ?_
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  change g (B (K w)) = A (K.symm (B.symm (B (K w))))
  rw [B.symm_apply_apply, K.symm_apply_apply, ← hTA hw.1, (hTv w (hUs hw.1)).2, ← hαB hw.2]

theorem isStableHomeomorph_or_reflected (n : ℕ) [NeZero n] (hn : 6 ≤ n)
    (g : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) :
    IsStableHomeomorph g ∨ IsStableHomeomorph (g * coordinateReflection 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (mem_stableOrReflectedHomeomorphs_iff g).mp (mem_stableOrReflected_of_six_le m hn g)

end Novikov
