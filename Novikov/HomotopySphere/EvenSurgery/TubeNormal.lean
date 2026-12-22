module

public import Novikov.HomotopySphere.EvenSurgery.NormalData
public import Novikov.HomotopySphere.OddSurgery.Representation.Embedding

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module Bundle
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney (Ambient)
open Framed (HasFrame IsFrameOf normalProjection)

universe u

namespace NormalData

variable {n j : ℕ} {V : Type u} [TopologicalSpace V] [T2Space V] [SecondCountableTopology V]
  [ChartedSpace (Fin (n + 1) → ℝ) V] [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V]
  (D : NormalData n j V)

theorem exists_smooth_transverse
    (hfr : HasFrame (EuclideanSpace ℝ (Fin (j + 1))) D.normal) :
    ∃ ν : HandleSphere (j + 2) →
        EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N),
      ContMDiff (𝓡 (j + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N)) ∞ ν ∧
      (∀ s v, ν s v ∈ D.ambient.tangent (D.lift s)) ∧
      ∀ s v, normalProjection (𝓡 (j + 1)) D.immersion s (ν s v) = 0 → v = 0 := by
  obtain ⟨N, hN⟩ := hfr
  have hNN (s) (v) : D.normal s (N s v) = N s v := by
    have h : N s v ∈ range (D.normal s) := hN.range_eq s ▸ mem_range_self v
    obtain ⟨w, hw⟩ := h
    rw [← hw]
    exact DFunLike.congr_fun (D.normal_idem s) w
  obtain ⟨c, hc, hlow⟩ : ∃ c > (0 : ℝ), ∀ s v, c * ‖v‖ ≤ ‖N s v‖ := by
    obtain ⟨κ, hκ, h⟩ := Framed.exists_normal_lower_bound
      (V := EuclideanSpace ℝ (Fin (j + 1))) (F := EuclideanSpace ℝ (Fin D.ambient.N))
      (Q := fun _ : HandleSphere (j + 2) => ContinuousLinearMap.id ℝ _) (L := N) continuous_const
      hN.continuous fun s v _ hv => (injective_iff_map_eq_zero (N s)).1 (hN.injective s) v hv
    exact ⟨2 * κ, mul_pos two_pos hκ, fun s v => h s v rfl⟩
  obtain ⟨n₀, hn₀, -⟩ := hN.continuous.exists_contMDiff_approx (𝓡 (j + 1)) (⊤ : ℕ∞)
    (ε := fun _ => c / 2) continuous_const fun _ => half_pos hc
  set ν : HandleSphere (j + 2) →
      EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N) := fun s =>
    (D.ambient.proj (D.lift s)).comp (n₀ s) with hν
  have hνs : ContMDiff (𝓡 (j + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N)) ∞ ν :=
    (D.ambient.contMDiff_proj.comp D.smooth_lift).clm_comp n₀.contMDiff
  have hνmem (s) (v) : ν s v ∈ D.ambient.tangent (D.lift s) :=
    Submodule.starProjection_apply_mem _ _
  have htr (s) (v) (hv : normalProjection (𝓡 (j + 1)) D.immersion s (ν s v) = 0) : v = 0 := by
    by_contra hv0
    have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have hNm : N s v ∈ D.ambient.tangent (D.lift s) := hNN s v ▸ D.normal_mem s _
    have hNfix : normalProjection (𝓡 (j + 1)) D.immersion s (N s v) = N s v := by
      conv_lhs => rw [← hNN s v]
      rw [D.normalProjection_normal, hNN]
    have h1 : N s v - ν s v = D.ambient.proj (D.lift s) (N s v - n₀ s v) := by
      rw [map_sub, D.proj_apply_of_mem s hNm]
      rfl
    have h2 : ‖N s v - ν s v‖ ≤ c / 2 * ‖v‖ := by
      rw [h1]
      refine (Submodule.norm_starProjection_apply_le _ _).trans ?_
      have h3 : ‖n₀ s - N s‖ ≤ c / 2 := by
        rw [← dist_eq_norm]
        exact (hn₀ s).le
      have h4 := (n₀ s - N s).le_of_opNorm_le h3 v
      rwa [sub_apply, norm_sub_rev] at h4
    have h5 : ‖N s v‖ ≤ c / 2 * ‖v‖ := by
      have h6 : normalProjection (𝓡 (j + 1)) D.immersion s (N s v - ν s v) = N s v := by
        rw [map_sub, hNfix, hv, sub_zero]
      refine le_trans ?_ h2
      conv_lhs => rw [← h6]
      have h7 : ∀ z, ‖normalProjection (𝓡 (j + 1)) D.immersion s z‖ ≤ ‖z‖ := fun z => by
        have e : normalProjection (𝓡 (j + 1)) D.immersion s = (LinearMap.range
            (Framed.derivativeMap (𝓡 (j + 1)) D.immersion s).toLinearMap)ᗮ.starProjection := by
          rw [Submodule.starProjection_orthogonal, Framed.starProjection_range_eq
            (Framed.injective_derivativeMap (𝓡 (j + 1)) D.injective_immersion s)]
          rfl
        rw [e]
        exact Submodule.norm_starProjection_apply_le _ z
      exact h7 _
    have h8 := (hlow s v).trans h5
    nlinarith [mul_pos hc hvpos]
  exact ⟨ν, hνs, hνmem, htr⟩

theorem isLocalDiffeomorphAt_retract (hn : j + 1 + (j + 1) = n + 1)
    {ν : HandleSphere (j + 2) →
      EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N)}
    (hνs : ContMDiff (𝓡 (j + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N)) ∞ ν)
    (hνmem : ∀ s v, ν s v ∈ D.ambient.tangent (D.lift s))
    (htr : ∀ s v, normalProjection (𝓡 (j + 1)) D.immersion s (ν s v) = 0 → v = 0)
    (s : HandleSphere (j + 2)) :
    IsLocalDiffeomorphAt ((𝓡 (j + 1)).prod (𝓡 (j + 1))) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
      (fun p : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 1)) =>
        D.ambient.retract (D.immersion p.1 + ν p.1 p.2)) (s, 0) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set Ψ : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 1)) →
      EuclideanSpace ℝ (Fin D.ambient.N) := fun p => D.immersion p.1 + ν p.1 p.2 with hΨ
  have hΨs : ContMDiff ((𝓡 (j + 1)).prod (𝓡 (j + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) ∞ Ψ :=
    (D.contMDiff_immersion.comp contMDiff_fst).add
      ((hνs.comp contMDiff_fst).clm_apply contMDiff_snd)
  set S : Set (EuclideanSpace ℝ (Fin D.ambient.N)) := {w | ∀ᶠ w' in 𝓝 w,
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞
      D.ambient.retract w'} with hS
  have hSo : IsOpen S := isOpen_setOfPred_eventually_nhds
  set G : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 1)) →
      V := fun p => D.ambient.retract (Ψ p) with hG
  set U := Ψ ⁻¹' S with hU
  have hUo : IsOpen U := hSo.preimage hΨs.continuous
  have hGs : ContMDiffOn ((𝓡 (j + 1)).prod (𝓡 (j + 1))) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ G U :=
    fun p hp => ((Filter.Eventually.self_of_nhds hp).comp p (hΨs p)).contMDiffWithinAt
  have hΨ0 (s) : Ψ (s, 0) = D.ambient.e (D.lift s) := by
    change D.immersion s + ν s 0 = _
    rw [map_zero, add_zero]
    rfl
  have h0U (s) : (s, 0) ∈ U := by
    change Ψ (s, 0) ∈ S
    rw [hΨ0]
    exact D.ambient.contMDiffAt_retract _
  have hG0 (s) : G (s, 0) = D.lift s := by
    change D.ambient.retract (Ψ (s, 0)) = _
    rw [hΨ0, D.ambient.retract_e]
  have hld0 : IsLocalDiffeomorphAt ((𝓡 (j + 1)).prod (𝓡 (j + 1)))
      𝓘(ℝ, Fin (n + 1) → ℝ) ∞ G (s, 0) := by
    set dG : EuclideanSpace ℝ (Fin (j + 1)) × EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ]
        (Fin (n + 1) → ℝ) :=
      mfderiv ((𝓡 (j + 1)).prod (𝓡 (j + 1))) 𝓘(ℝ, Fin (n + 1) → ℝ) G (s, 0) with hdG
    have hGd : MDifferentiableAt ((𝓡 (j + 1)).prod (𝓡 (j + 1))) 𝓘(ℝ, Fin (n + 1) → ℝ) G (s, 0) :=
      (hGs.contMDiffAt (hUo.mem_nhds (h0U s))).mdifferentiableAt hne
    have hinj : Injective dG := by
      set dΨ : EuclideanSpace ℝ (Fin (j + 1)) × EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin D.ambient.N) :=
        mfderiv ((𝓡 (j + 1)).prod (𝓡 (j + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) Ψ (s, 0)
        with hdΨ
      set dj : EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N) :=
        mfderiv (𝓡 (j + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) D.immersion s with hdj
      have hd : MDifferentiableAt ((𝓡 (j + 1)).prod (𝓡 (j + 1)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) Ψ (s, 0) := hΨs.mdifferentiableAt hne
      have hleft : ∀ a, dΨ (a, 0) = dj a := by
        intro a
        have h2 := (hd.hasMFDerivAt.comp s ((hasMFDerivAt_id s).prodMk
          (hasMFDerivAt_const (I' := 𝓡 (j + 1)) (0 : EuclideanSpace ℝ (Fin (j + 1))) s))).mfderiv
        have e : Ψ ∘ (fun y : HandleSphere (j + 2) =>
            (id y, (0 : EuclideanSpace ℝ (Fin (j + 1))))) = D.immersion :=
          funext fun y => by
            change D.immersion y + ν y 0 = D.immersion y
            rw [map_zero, add_zero]
        rw [e] at h2
        exact (DFunLike.congr_fun h2 a).symm
      have hright : ∀ w, dΨ (0, w) = ν s w := by
        intro w
        have h2 := (hd.hasMFDerivAt.comp (0 : EuclideanSpace ℝ (Fin (j + 1)))
          ((hasMFDerivAt_const (I := 𝓡 (j + 1)) s (0 : EuclideanSpace ℝ (Fin (j + 1)))).prodMk
            (hasMFDerivAt_id _))).mfderiv
        have e : Ψ ∘ Prod.mk s = fun v : EuclideanSpace ℝ (Fin (j + 1)) =>
            D.immersion s + ν s v := rfl
        rw [e, mfderiv_eq_fderiv, fderiv_const_add, (ν s).fderiv] at h2
        exact (DFunLike.congr_fun h2 w).symm
      have hsum : ∀ a w, dΨ (a, w) = dj a + ν s w := by
        intro a w
        rw [← hleft, ← hright, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
      set de : (Fin (n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin D.ambient.N) :=
        mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) D.ambient.e
          (D.lift s) with hde
      set dr : EuclideanSpace ℝ (Fin D.ambient.N) →L[ℝ] (Fin (n + 1) → ℝ) :=
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N)) 𝓘(ℝ, Fin (n + 1) → ℝ) D.ambient.retract
          (Ψ (s, 0)) with hdr
      have hr : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N))
          𝓘(ℝ, Fin (n + 1) → ℝ) D.ambient.retract (Ψ (s, 0)) :=
        (Filter.Eventually.self_of_nhds (h0U s)).mdifferentiableAt hne
      have hGc : ∀ v, dG v = dr (dΨ v) := fun v =>
        DFunLike.congr_fun (mfderiv_comp (s, (0 : EuclideanSpace ℝ (Fin (j + 1)))) hr hd) v
      have hre : ∀ v, dr (de v) = v := by
        intro v
        have hr' : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin D.ambient.N))
            𝓘(ℝ, Fin (n + 1) → ℝ) D.ambient.retract (D.ambient.e (D.lift s)) :=
          hΨ0 s ▸ hr
        have h2 := mfderiv_comp (D.lift s) hr' (D.ambient.contMDiff.mdifferentiableAt hne)
        rw [show D.ambient.retract ∘ D.ambient.e = id from funext D.ambient.retract_e,
          mfderiv_id] at h2
        have h3 := (DFunLike.congr_fun h2 v).symm
        rw [hdr, hΨ0]
        exact h3
      refine (injective_iff_map_eq_zero dG).2 fun v hv => ?_
      obtain ⟨a, w⟩ := v
      obtain ⟨z, hz⟩ : ν s w ∈ LinearMap.range de.toLinearMap := hνmem s w
      have h1 : dj a = de ((show EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] (Fin (n + 1) → ℝ) from
          mfderiv (𝓡 (j + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) D.lift s) a) := D.mfderiv_immersion s a
      have h2 : dj a + ν s w = de ((show EuclideanSpace ℝ (Fin (j + 1)) →L[ℝ] (Fin (n + 1) → ℝ)
          from mfderiv (𝓡 (j + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ) D.lift s) a + z) := by
        rw [map_add, ← h1]
        exact congrArg _ hz.symm
      have h3 : dj a + ν s w = 0 := by
        rw [hGc, hsum, h2, hre] at hv
        rw [h2, hv, map_zero]
      have h4 := congrArg (normalProjection (𝓡 (j + 1)) D.immersion s) h3
      rw [map_add, show normalProjection (𝓡 (j + 1)) D.immersion s (dj a) = 0 from
        Framed.normalProjection_mfderiv (𝓡 (j + 1)) D.injective_immersion s a, zero_add,
        map_zero] at h4
      have hw := htr s w h4
      rw [hw, map_zero, add_zero] at h3
      exact Prod.ext (D.injective_immersion s a h3) hw
    let e := (dG.toLinearMap.linearEquivOfInjective hinj (by
      rw [finrank_prod, finrank_euclideanSpace_fin, finrank_fin_fun]
      omega)).toContinuousLinearEquiv
    refine EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt hUo hGs (h0U s) e ?_
    exact hGd.hasMFDerivAt
  exact hld0

theorem exists_tubular {G : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 1)) → V}
    (hld0 : ∀ s, IsLocalDiffeomorphAt ((𝓡 (j + 1)).prod (𝓡 (j + 1)))
      𝓘(ℝ, Fin (n + 1) → ℝ) ∞ G (s, 0))
    (hG0 : ∀ s, G (s, 0) = D.lift s) :
    ∃ τ : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 1)) → V,
      IsLocalDiffeomorph ((𝓡 (j + 1)).prod (𝓡 (j + 1))) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ τ ∧
        Injective τ ∧ ∀ s, τ (s, 0) = D.lift s := by
  set W : Set (HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 1))) :=
    {p | ∃ Φ : PartialDiffeomorph ((𝓡 (j + 1)).prod (𝓡 (j + 1))) 𝓘(ℝ, Fin (n + 1) → ℝ)
      (HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 1)))
      V ∞, p ∈ Φ.source ∧ EqOn G Φ Φ.source}
    with hW
  have hWo : IsOpen W := by
    refine isOpen_iff_mem_nhds.2 fun p hp => ?_
    obtain ⟨Φ, hpΦ, heq⟩ := hp
    exact mem_of_superset (Φ.open_source.mem_nhds hpΦ) fun q hq => ⟨Φ, hq, heq⟩
  have h0W (s) : (s, 0) ∈ W := by
    refine ⟨(hld0 s).localInverse.symm, (hld0 s).localInverse_mem_target, fun q hq => ?_⟩
    have h₁ := (hld0 s).localInverse_right_inv
      ((hld0 s).localInverse.symm.toPartialEquiv.map_source hq)
    have h₂ : (hld0 s).localInverse ((hld0 s).localInverse.symm q) = q :=
      (hld0 s).localInverse.symm.toPartialEquiv.left_inv hq
    rwa [h₂] at h₁
  have hldW (p) (hp : p ∈ W) : IsLocalDiffeomorphAt ((𝓡 (j + 1)).prod (𝓡 (j + 1)))
      𝓘(ℝ, Fin (n + 1) → ℝ) ∞ G p := by
    obtain ⟨Φ, hpΦ, heq⟩ := hp
    exact Framed.isLocalDiffeomorphAt_of_eqOn Φ hpΦ heq
  set Z : Set (HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 1))) :=
    range fun s : HandleSphere (j + 2) => (s, 0) with hZ
  have hcore : InjOn G Z := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    rw [hG0, hG0] at hxy
    rw [D.injective_lift hxy]
  obtain ⟨N', hN', hNinj⟩ := hcore.exists_mem_nhdsSet
    (isCompact_range (continuous_id.prodMk continuous_const))
    (by
      rintro _ ⟨s, rfl⟩
      exact (hld0 s).contMDiffAt.continuousAt) (by
      rintro _ ⟨s, rfl⟩
      have h := hld0 s
      refine ⟨h.localInverse.target,
        h.localInverse.open_target.mem_nhds h.localInverse_mem_target, fun a ha b hb e => ?_⟩
      exact (h.localInverse_left_inv ha).symm.trans
        ((congrArg h.localInverse e).trans (h.localInverse_left_inv hb)))
  obtain ⟨N'', hN''o, hZN, hN''N⟩ := mem_nhdsSet_iff_exists.1 hN'
  obtain ⟨a, b, -, hbo, ha, hb, hab⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set (HandleSphere (j + 2))))
    (isCompact_singleton (x := (0 : EuclideanSpace ℝ (Fin (j + 1))))) (hN''o.inter hWo)
    (by
      rintro ⟨x, v⟩ ⟨-, hv⟩
      rw [mem_singleton_iff] at hv
      subst hv
      exact ⟨hZN ⟨x, rfl⟩, h0W x⟩)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hbo 0 (hb rfl)
  set ρ := ballDiffeomorph (j + 1) hε with hρ
  have hρ0 : ρ 0 = 0 := by
    change ε • OpenPartialHomeomorph.univUnitBall (0 : EuclideanSpace ℝ (Fin (j + 1))) = 0
    rw [OpenPartialHomeomorph.univUnitBall_apply_zero, smul_zero]
  have hmem (p : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 1))) :
      (p.1, ρ p.2) ∈ N'' ∩ W :=
    hab ⟨ha (mem_univ _), hball (ρ.map_source (mem_univ p.2))⟩
  let τ : HandleSphere (j + 2) × EuclideanSpace ℝ (Fin (j + 1)) → V := fun p =>
    G (p.1, ρ p.2)
  have hρinj : Injective ρ := fun v w h => by
    have := congrArg ρ.symm h
    rwa [show ρ.symm (ρ v) = v from ρ.left_inv (mem_univ v),
      show ρ.symm (ρ w) = w from ρ.left_inv (mem_univ w)] at this
  refine ⟨τ, fun p => ?_, fun p q hpq => ?_, fun s => ?_⟩
  · have h₁ : IsLocalDiffeomorphAt ((𝓡 (j + 1)).prod (𝓡 (j + 1))) ((𝓡 (j + 1)).prod (𝓡 (j + 1)))
        ∞ (Prod.map (id : HandleSphere (j + 2) → HandleSphere (j + 2)) ρ) p :=
      OddSurgery.Representation.isLocalDiffeomorphAt_prodMap_id
        (ρ.isLocalDiffeomorphAt _ _ _ (mem_univ p.2))
    exact h₁.comp 𝓘(ℝ, Fin (n + 1) → ℝ) _ (hldW _ (hmem p).2)
  · have h := hNinj (hN''N (hmem p).1) (hN''N (hmem q).1) hpq
    exact Prod.ext (Prod.ext_iff.1 h).1 (hρinj (Prod.ext_iff.1 h).2)
  · change G (s, ρ 0) = D.lift s
    rw [hρ0, hG0]

end NormalData

end Novikov.HomotopySphere.EvenSurgery
