module

public import Novikov.HomotopySphere.Framed.Parallelizable.NormalFrame
public import Novikov.HomotopySphere.Framed.Cobordant.Tubular
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.Framed

section Inverse

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [J.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

theorem exists_partialDiffeomorph_of_bijective_mfderiv {f : M → W} {s : Set M}
    (hs : IsOpen s) (hf : ContMDiffOn J 𝓘(ℝ, W) ∞ f s) (p : M) (hps : p ∈ s)
    (h : Bijective (mfderiv J 𝓘(ℝ, W) f p)) :
    ∃ Φ : PartialDiffeomorph J 𝓘(ℝ, W) M W ∞,
      p ∈ Φ.source ∧ Φ.source ⊆ s ∧ EqOn f Φ Φ.source := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set c := extChartAt J p with hc
  set g : E → W := f ∘ c.symm with hg
  set T : Set E := c.target ∩ c.symm ⁻¹' s with hT
  have htarget : IsOpen T :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hs
  have hgs : ContDiffOn ℝ ∞ g T :=
    contMDiffOn_iff_contDiffOn.mp (hf.comp ((contMDiffOn_extChartAt_symm p).mono
      inter_subset_left) fun _ hz => hz.2)
  have hp : p ∈ c.source := mem_extChartAt_source p
  set a := c p with ha
  have haT : a ∈ T := ⟨c.map_source hp, by
    change c.symm (c p) ∈ s
    rwa [c.left_inv hp]⟩
  have hgd : ∀ z ∈ T, ContDiffAt ℝ ∞ g z := fun z hz =>
    hgs.contDiffAt (htarget.mem_nhds hz)
  have hder : Bijective (fderiv ℝ g a) := by
    have hd : MDifferentiableAt J 𝓘(ℝ, W) f p :=
      (hf.contMDiffAt (hs.mem_nhds hps)).mdifferentiableAt (by simp)
    have e : (show E →L[ℝ] W from mfderiv J 𝓘(ℝ, W) f p) = fderiv ℝ g a := by
      refine hd.mfderiv.trans ?_
      rw [J.range_eq_univ, fderivWithin_univ]
      rfl
    rw [← e]
    exact h
  have hunit : ∀ A : E →L[ℝ] W, Bijective A → ∃ e : E ≃L[ℝ] W, (e : E →L[ℝ] W) = A := by
    intro A hA
    exact ⟨(LinearEquiv.ofBijective A.toLinearMap hA).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩
  obtain ⟨e₀, he₀⟩ := hunit _ hder
  have hfd : ∀ z ∈ T, HasFDerivAt g (fderiv ℝ g z) z := fun z hz =>
    ((hgd z hz).differentiableAt (by simp)).hasFDerivAt
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set G := (hgd a haT).toOpenPartialHomeomorph g (f' := e₀) (he₀ ▸ hfd a haT) h1 with hG
  have haG : a ∈ G.source :=
    (hgd a haT).mem_toOpenPartialHomeomorph_source (he₀ ▸ hfd a haT) h1
  set good : Set E := T ∩ (fderiv ℝ g) ⁻¹' range ((↑) : (E ≃L[ℝ] W) → E →L[ℝ] W)
    with hgood
  have hgoodo : IsOpen good :=
    (hgs.continuousOn_fderiv_of_isOpen htarget (mod_cast le_top)).isOpen_inter_preimage htarget
      ContinuousLinearEquiv.isOpen
  have hagood : a ∈ good := ⟨haT, e₀, he₀⟩
  set G' := G.restr good with hG'
  have haG' : a ∈ G'.source := by
    rw [hG', G.restr_source' _ hgoodo]
    exact ⟨haG, hagood⟩
  have hsrc : ∀ z ∈ G'.source, z ∈ good := by
    intro z hz
    rw [hG', G.restr_source' _ hgoodo] at hz
    exact hz.2
  have hGg : ∀ z, G' z = g z := fun _ => rfl
  have hinv : ContMDiffOn 𝓘(ℝ, W) 𝓘(ℝ, E) ∞ G'.symm G'.target := by
    refine contMDiffOn_iff_contDiffOn.mpr fun y hy => ?_
    have hz := hsrc _ (G'.map_target hy)
    obtain ⟨e, he⟩ := hz.2
    refine (G'.contDiffAt_symm (f₀' := e) hy ?_ (hgd _ hz.1)).contDiffWithinAt
    exact he ▸ hfd _ hz.1
  set Φ₁ : PartialDiffeomorph J 𝓘(ℝ, E) M E ∞ :=
    { toPartialEquiv := c
      open_source := isOpen_extChartAt_source p
      open_target := isOpen_extChartAt_target p
      contMDiffOn_toFun := by
        rw [hc, extChartAt_source]
        exact contMDiffOn_extChartAt
      contMDiffOn_invFun := contMDiffOn_extChartAt_symm p } with hΦ₁
  set Φ₂ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, W) E W ∞ :=
    { toPartialEquiv := G'.toPartialEquiv
      open_source := G'.open_source
      open_target := G'.open_target
      contMDiffOn_toFun := by
        refine contMDiffOn_iff_contDiffOn.mpr ?_
        exact hgs.mono fun z hz => (hsrc z hz).1
      contMDiffOn_invFun := hinv } with hΦ₂
  refine ⟨Φ₁.trans Φ₂, ⟨hp, haG'⟩, fun q hq => ?_, fun q hq => ?_⟩
  · have h2 := (hsrc _ hq.2).1.2
    change c.symm (c q) ∈ s at h2
    rwa [c.left_inv hq.1] at h2
  · change f q = g (c q)
    exact congrArg f (c.left_inv hq.1).symm

end Inverse

theorem isLocalDiffeomorphAt_of_eqOn {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    (Φ : PartialDiffeomorph I I' M N ∞) {p : M} (hp : p ∈ Φ.source) (h : EqOn f Φ Φ.source) :
    IsLocalDiffeomorphAt I I' ∞ f p := by
  let Ψ : PartialDiffeomorph I I' M N ∞ :=
    { toFun := f
      invFun := Φ.invFun
      source := Φ.source
      target := Φ.target
      map_source' := fun x hx => by
        rw [h hx]
        exact Φ.map_source' hx
      map_target' := Φ.map_target'
      left_inv' := fun x hx => by
        rw [h hx]
        exact Φ.left_inv' hx
      right_inv' := fun y hy => (h (Φ.map_target' hy)).trans (Φ.right_inv' hy)
      open_source := Φ.open_source
      open_target := Φ.open_target
      contMDiffOn_toFun := Φ.contMDiffOn_toFun.congr h
      contMDiffOn_invFun := Φ.contMDiffOn_invFun }
  exact Ψ.isLocalDiffeomorphAt _ _ _ hp

section Tube

variable {n k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Fin n → ℝ) M] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M] {F : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {j : M → F}

theorem exists_smooth_transverse_frame
    (hi : ∀ x (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x),
      mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, F) j x v = 0 → v = 0)
    (B : M → EuclideanSpace ℝ (Fin k) →L[ℝ] F)
    (hB : IsFrameOf (normalProjection 𝓘(ℝ, Fin n → ℝ) j) B) :
    ∃ A : M → EuclideanSpace ℝ (Fin k) →L[ℝ] F,
      ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin k) →L[ℝ] F) ∞ A ∧
        ∀ x v, normalProjection 𝓘(ℝ, Fin n → ℝ) j x (A x v) = 0 → v = 0 := by
  set P := normalProjection 𝓘(ℝ, Fin n → ℝ) j with hP
  have hPnorm : ∀ x w, ‖P x w‖ ≤ ‖w‖ := by
    intro x w
    set D := derivativeMap 𝓘(ℝ, Fin n → ℝ) j x
    have e : P x = (LinearMap.range D.toLinearMap)ᗮ.starProjection := by
      rw [Submodule.starProjection_orthogonal,
        starProjection_range_eq (injective_derivativeMap _ hi x)]
      rfl
    rw [e]
    exact Submodule.norm_starProjection_apply_le _ w
  obtain ⟨c, hc, hlow⟩ : ∃ c > (0 : ℝ), ∀ x v, c * ‖v‖ ≤ ‖B x v‖ := by
    obtain ⟨κ, hκ, h⟩ := exists_normal_lower_bound (V := EuclideanSpace ℝ (Fin k)) (F := F)
      (Q := fun _ : M => ContinuousLinearMap.id ℝ _) (L := B) continuous_const hB.continuous
      fun x u _ hu => (injective_iff_map_eq_zero (B x)).mp (hB.injective x) u hu
    exact ⟨2 * κ, mul_pos two_pos hκ, fun x v => h x v rfl⟩
  obtain ⟨A, hA, -⟩ := hB.continuous.exists_contMDiff_approx 𝓘(ℝ, Fin n → ℝ) (⊤ : ℕ∞)
    (ε := fun _ => c / 2) continuous_const fun _ => half_pos hc
  refine ⟨A, A.contMDiff, fun x v hv => ?_⟩
  by_contra hv0
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hfix : P x (B x v) = B x v := by
    have h : B x v ∈ range (P x) := hB.range_eq x ▸ mem_range_self v
    obtain ⟨w, hw⟩ := h
    rw [← hw]
    exact DFunLike.congr_fun (normalProjection_idem _ hi x) w
  have h1 : P x (B x v - A x v) = B x v := by
    rw [map_sub, hfix, hv, sub_zero]
  have h2 : ‖B x v‖ ≤ c / 2 * ‖v‖ := by
    conv_lhs => rw [← h1]
    refine (hPnorm x _).trans ?_
    have h3 : ‖A x - B x‖ ≤ c / 2 := by
      rw [← dist_eq_norm]
      exact (hA x).le
    have h4 := (A x - B x).le_of_opNorm_le h3 v
    rwa [sub_apply, norm_sub_rev] at h4
  have h5 := (hlow x v).trans h2
  nlinarith [mul_pos hc hvpos]

theorem exists_tubeMap (hj : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, F) ∞ j) (hjinj : Injective j)
    (hi : ∀ x (v : TangentSpace 𝓘(ℝ, Fin n → ℝ) x),
      mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, F) j x v = 0 → v = 0)
    (hF : finrank ℝ F = n + k) (B : M → EuclideanSpace ℝ (Fin k) →L[ℝ] F)
    (hB : IsFrameOf (normalProjection 𝓘(ℝ, Fin n → ℝ) j) B) :
    ∃ τ : M × (Fin k → ℝ) → F, IsOpenEmbedding τ ∧
      IsLocalDiffeomorph (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, F) ∞ τ := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨A, hA, htr⟩ := exists_smooth_transverse_frame hi B hB
  set Ψ : M × EuclideanSpace ℝ (Fin k) → F := fun p => j p.1 + A p.1 p.2 with hΨ
  have hΨs : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) 𝓘(ℝ, F) ∞ Ψ :=
    (hj.comp contMDiff_fst).add ((hA.comp contMDiff_fst).clm_apply contMDiff_snd)
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hzero : ∀ x, ∃ Φ : PartialDiffeomorph
      (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) 𝓘(ℝ, F)
      (M × EuclideanSpace ℝ (Fin k)) F ∞, (x, 0) ∈ Φ.source ∧ EqOn Ψ Φ Φ.source := by
    intro x
    suffices h : Bijective (mfderiv (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        𝓘(ℝ, F) Ψ (x, 0)) by
      obtain ⟨Φ, h1, -, h2⟩ := exists_partialDiffeomorph_of_bijective_mfderiv _ isOpen_univ
        hΨs.contMDiffOn (x, 0) (mem_univ _) h
      exact ⟨Φ, h1, h2⟩
    set D : (Fin n → ℝ) × EuclideanSpace ℝ (Fin k) →L[ℝ] F :=
      mfderiv (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) 𝓘(ℝ, F) Ψ (x, 0) with hD
    set Dj : (Fin n → ℝ) →L[ℝ] F := mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, F) j x with hDj
    have hd : MDifferentiableAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        𝓘(ℝ, F) Ψ (x, 0) := hΨs.mdifferentiableAt h1
    have hleft : ∀ u, D (u, 0) = Dj u := by
      intro u
      have h2 := (hd.hasMFDerivAt.comp x ((hasMFDerivAt_id x).prodMk
        (hasMFDerivAt_const (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
          (0 : EuclideanSpace ℝ (Fin k)) x))).mfderiv
      have e : Ψ ∘ (fun y : M => (id y, (0 : EuclideanSpace ℝ (Fin k)))) = j :=
        funext fun y => by simp [hΨ]
      rw [e] at h2
      exact (DFunLike.congr_fun h2 u).symm
    have hright : ∀ w, D (0, w) = A x w := by
      intro w
      have h2 := (hd.hasMFDerivAt.comp (0 : EuclideanSpace ℝ (Fin k))
        ((hasMFDerivAt_const (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) x
          (0 : EuclideanSpace ℝ (Fin k))).prodMk (hasMFDerivAt_id _))).mfderiv
      have e : Ψ ∘ Prod.mk x = fun v : EuclideanSpace ℝ (Fin k) => j x + A x v := rfl
      rw [e, mfderiv_eq_fderiv, fderiv_const_add, (A x).fderiv] at h2
      exact (DFunLike.congr_fun h2 w).symm
    have hsum : ∀ u w, D (u, w) = Dj u + A x w := by
      intro u w
      rw [← hleft, ← hright, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have hinj : Injective D := by
      refine (injective_iff_map_eq_zero D).mpr fun v hv => ?_
      obtain ⟨u, w⟩ := v
      rw [hsum] at hv
      have h2 := congrArg (normalProjection 𝓘(ℝ, Fin n → ℝ) j x) hv
      rw [map_add, normalProjection_mfderiv _ hi x u, zero_add, map_zero] at h2
      have hw := htr x w h2
      rw [hw, map_zero, add_zero] at hv
      exact Prod.ext (hi x u hv) hw
    have hdim : finrank ℝ ((Fin n → ℝ) × EuclideanSpace ℝ (Fin k)) = finrank ℝ F := by
      rw [finrank_prod, finrank_fin_fun, finrank_euclideanSpace_fin, hF]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := D.toLinearMap)).mp hinj⟩
  set good : Set (M × EuclideanSpace ℝ (Fin k)) := {p | ∃ Φ : PartialDiffeomorph
      (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) 𝓘(ℝ, F)
      (M × EuclideanSpace ℝ (Fin k)) F ∞, p ∈ Φ.source ∧ EqOn Ψ Φ Φ.source} with hgood
  have hgoodo : IsOpen good := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    obtain ⟨Φ, hpΦ, heq⟩ := hp
    exact mem_of_superset (Φ.open_source.mem_nhds hpΦ) fun q hq => ⟨Φ, hq, heq⟩
  set Z : Set (M × EuclideanSpace ℝ (Fin k)) := range fun x : M => (x, 0) with hZ
  have hZc : IsCompact Z := isCompact_range (continuous_id.prodMk continuous_const)
  have hZinj : InjOn Ψ Z := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
    simp only [hΨ, map_zero, add_zero] at hxy
    rw [hjinj hxy]
  have hloc : ∀ p ∈ Z, ∃ u ∈ 𝓝 p, InjOn Ψ u := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨Φ, hpΦ, heq⟩ := hzero x
    refine ⟨Φ.source, Φ.open_source.mem_nhds hpΦ, fun a ha b hb hab => ?_⟩
    rw [heq ha, heq hb] at hab
    exact Φ.toPartialEquiv.injOn ha hb hab
  obtain ⟨t, ht, htinj⟩ := hZinj.exists_mem_nhdsSet hZc
    (fun p _ => hΨs.continuous.continuousAt) hloc
  set U : Set (M × EuclideanSpace ℝ (Fin k)) := interior t ∩ good with hU
  have hUo : IsOpen U := isOpen_interior.inter hgoodo
  have hZU : (univ : Set M) ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin k))) ⊆ U := by
    rintro ⟨x, v⟩ ⟨-, rfl⟩
    exact ⟨subset_interior_iff_mem_nhdsSet.mpr ht ⟨x, rfl⟩, hzero x⟩
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hUo hZU
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hv 0 (h0v rfl)
  have hsub : ∀ x : M, ∀ w : EuclideanSpace ℝ (Fin k), ‖w‖ < δ → (x, w) ∈ U := fun x w hw =>
    huv ⟨hu (mem_univ x), hball (mem_ball_zero_iff.mpr hw)⟩
  set T : (Fin k → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) := (EuclideanSpace.equiv (Fin k) ℝ).symm
    with hT
  set ρ : (Fin k → ℝ) → EuclideanSpace ℝ (Fin k) := fun v =>
    δ • OpenPartialHomeomorph.univUnitBall (T v) with hρ
  have hρnorm : ∀ v, ‖ρ v‖ < δ := by
    intro v
    have h2 : OpenPartialHomeomorph.univUnitBall (T v) ∈ ball (0 : EuclideanSpace ℝ (Fin k)) 1 :=
      OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)
    rw [mem_ball_zero_iff] at h2
    rw [hρ, norm_smul, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ h2
  have hρinj : Injective ρ := by
    intro a b hab
    have h2 := smul_right_injective _ hδ.ne' hab
    exact T.injective (OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _) h2)
  have hρs : ContDiff ℝ ∞ ρ :=
    (OpenPartialHomeomorph.contDiff_univUnitBall.comp T.contDiff).const_smul δ
  have hρd : ∀ v, Bijective (fderiv ℝ ρ v) := by
    intro v
    set y := OpenPartialHomeomorph.univUnitBall (T v) with hy
    have hyb : y ∈ ball (0 : EuclideanSpace ℝ (Fin k)) 1 :=
      OpenPartialHomeomorph.univUnitBall.map_source (mem_univ _)
    set g : EuclideanSpace ℝ (Fin k) → (Fin k → ℝ) := fun z =>
      T.symm (OpenPartialHomeomorph.univUnitBall.symm (δ⁻¹ • z)) with hg
    have hgρ : g ∘ ρ = id := funext fun w => by
      change T.symm (OpenPartialHomeomorph.univUnitBall.symm (δ⁻¹ • δ •
        OpenPartialHomeomorph.univUnitBall (T w))) = w
      rw [inv_smul_smul₀ hδ.ne', OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ _),
        T.symm_apply_apply]
    have hρv : δ⁻¹ • ρ v = y := inv_smul_smul₀ hδ.ne' y
    have hgd : DifferentiableAt ℝ g (ρ v) := by
      have h2 : DifferentiableAt ℝ OpenPartialHomeomorph.univUnitBall.symm (δ⁻¹ • ρ v) := by
        rw [hρv]
        exact ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).contDiffAt
          (isOpen_ball.mem_nhds hyb)).differentiableAt one_ne_zero
      exact T.symm.differentiableAt.comp _
        (h2.comp _ (differentiableAt_id.const_smul δ⁻¹))
    have hc := fderiv_comp v hgd ((hρs.differentiable h1) v)
    rw [hgρ, fderiv_id] at hc
    have hinj : Injective (fderiv ℝ ρ v) := fun a b hab => by
      have ha := DFunLike.congr_fun hc a
      have hb := DFunLike.congr_fun hc b
      change a = fderiv ℝ g (ρ v) (fderiv ℝ ρ v a) at ha
      change b = fderiv ℝ g (ρ v) (fderiv ℝ ρ v b) at hb
      rw [ha, hb, hab]
    have hdim : finrank ℝ (Fin k → ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin k)) := by
      rw [finrank_fin_fun, finrank_euclideanSpace_fin]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
      (f := (fderiv ℝ ρ v).toLinearMap)).mp hinj⟩
  set τ : M × (Fin k → ℝ) → F := Ψ ∘ Prod.map id ρ with hτ
  have hρm : ContMDiff (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin k → ℝ))
      (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) ∞ (Prod.map (id : M → M) ρ) :=
    contMDiff_id.prodMap hρs.contMDiff
  have hτloc : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, F) ∞
      τ p := by
    rintro ⟨x, v⟩
    obtain ⟨Φ, hΦ, heq⟩ : (x, ρ v) ∈ good := (hsub x _ (hρnorm v)).2
    have hgp := isLocalDiffeomorphAt_of_eqOn Φ hΦ heq
    have hdΨ : MDifferentiableAt (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        𝓘(ℝ, F) Ψ (x, ρ v) := hΨs.mdifferentiableAt h1
    have hdρ : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ρ v :=
      hρs.contMDiff.mdifferentiableAt h1
    have hc := mfderiv_comp (I' := 𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      (x, v) (g := Ψ) (f := Prod.map (id : M → M) ρ) hdΨ (hρm.mdifferentiableAt h1)
    have hm : mfderiv (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin k → ℝ))
          (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (Prod.map (id : M → M) ρ)
          (x, v) =
        (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (id : M → M) x).prodMap
          (mfderiv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ρ v) :=
      mfderiv_prodMap mdifferentiableAt_id hdρ
    have hbij : Bijective (mfderiv (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin k → ℝ))
          (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (Prod.map (id : M → M) ρ)
          (x, v)) := by
      rw [hm, mfderiv_id, mfderiv_eq_fderiv]
      exact Bijective.prodMap bijective_id (hρd v)
    have hΨb : Bijective (mfderiv (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        𝓘(ℝ, F) Ψ (x, ρ v)) := (hgp.mfderivToContinuousLinearEquiv h1).bijective
    obtain ⟨Φ', hΦ', -, heq'⟩ :=
      exists_partialDiffeomorph_of_bijective_mfderiv _ isOpen_univ (hΨs.comp hρm).contMDiffOn
        (x, v) (mem_univ _) (by
        rw [hc]
        exact hΨb.comp hbij)
    exact isLocalDiffeomorphAt_of_eqOn Φ' hΦ' heq'
  have hτinj : Injective τ := by
    rintro ⟨x, v⟩ ⟨y, w⟩ h
    have h2 := htinj (interior_subset (hsub x _ (hρnorm v)).1)
      (interior_subset (hsub y _ (hρnorm w)).1) h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h2
    exact Prod.ext h3 (hρinj h4)
  have hτd : IsLocalDiffeomorph (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, F) ∞ τ := hτloc
  exact ⟨τ, IsOpenEmbedding.of_continuous_injective_isOpenMap (hΨs.comp hρm).continuous hτinj
    hτd.isOpenMap, hτd⟩

end Tube

end Novikov.HomotopySphere.Framed
