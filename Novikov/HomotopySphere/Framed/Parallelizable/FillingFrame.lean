module

public import Novikov.HomotopySphere.Framed.Parallelizable.TubeEmbedding
public import Novikov.HomotopySphere.Framed.Parallelizable.NullHomotopic
public import Novikov.HomotopySphere.Framed.Parallelizable.Orient
public import Novikov.HomotopySphere.Framed.Cobordant.Embedding
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff unitInterval Topology.Homotopy RealInnerProductSpace

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization IsSmoothOpenEmbedding)

namespace Framed

theorem exists_normalFrame_filling {n N k : ℕ} (hk : k = n + 2) (hN : N = n + k)
    (M : OrientedHomotopySphere.{u} n) (V : CompactManifold.{u} (manifoldModel (n + 1)))
    [Nonempty M.space] [Nonempty V] (hV : IsParallelizable V)
    {c : M.space × EuclideanHalfSpace 1 → V}
    (hc : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) c)
    {j₀ : M.space → Fin N → ℝ} (hj : ContMDiff (closedModel n) 𝓘(ℝ, Fin N → ℝ) ∞ j₀)
    {f : V → (Fin N → ℝ) × ℝ}
    (hfs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ f)
    (hfd : ∀ w (v : TangentSpace (manifoldModel (n + 1)) w),
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) f w v = 0 → v = 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hfc : ∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ δ → f (c (x, s)) = (j₀ x, s.1 0)) :
    ∃ (Pn : V → (Fin N → ℝ) × ℝ →L[ℝ] (Fin N → ℝ) × ℝ)
      (B : V → (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ) (C cl : ℝ),
      Continuous B ∧ 0 < C ∧ 0 < cl ∧ (∀ w u, ‖Pn w u‖ ≤ C * ‖u‖) ∧
        (∀ w v, cl * ‖v‖ ≤ ‖B w v‖) ∧ (∀ w v, Pn w (B w v) = B w v) ∧
        (∀ w (z : TangentSpace (manifoldModel (n + 1)) w),
          Pn w (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) f w z) = 0) ∧
        ∀ x (s : EuclideanHalfSpace 1), s.1 0 < δ → ∀ v, (B (c (x, s)) v).2 = 0 := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨Φ, hΦ, hΦl⟩ := hV
  set Ev := EuclideanSpace ℝ (Fin N) with hEv
  set F := WithLp 2 (EuclideanSpace ℝ (Fin N) × ℝ) with hF
  set T : F ≃L[ℝ] (Fin N → ℝ) × ℝ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin N)) ℝ).trans
      ((EuclideanSpace.equiv (Fin N) ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)) with hT
  have hinner : ∀ a : F, ⟪a, T.symm (0, 1)⟫ = (T a).2 := by
    intro a
    refine (WithLp.prod_inner_apply a (T.symm (0, 1))).trans ?_
    change ⟪a.fst, (EuclideanSpace.equiv (Fin N) ℝ).symm 0⟫ + ⟪a.snd, (1 : ℝ)⟫ = a.snd
    rw [map_zero, inner_zero_right, zero_add, RCLike.inner_apply, conj_trivial, one_mul]
  set j : V → F := T.symm ∘ f with hj'
  have hjs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, F) ∞ j := T.symm.contDiff.contMDiff.comp hfs
  have hTf : ∀ w (v : TangentSpace (manifoldModel (n + 1)) w),
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j w v =
        T.symm (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) f w v) := by
    intro w v
    have h := mfderiv_comp (I' := 𝓘(ℝ, (Fin N → ℝ) × ℝ)) w
      (T.symm.differentiableAt.mdifferentiableAt) ((hfs w).mdifferentiableAt h1)
    rw [mfderiv_eq_fderiv, T.symm.fderiv] at h
    exact DFunLike.congr_fun h v
  have hji : ∀ w (v : TangentSpace (manifoldModel (n + 1)) w),
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j w v = 0 → v = 0 := by
    intro w v hv
    rw [hTf] at hv
    exact hfd w v (T.symm.injective (hv.trans (map_zero T.symm).symm))
  have hFr : finrank ℝ F = finrank ℝ (Fin (n + 1) → ℝ) + k := by
    rw [T.toLinearEquiv.finrank_eq, finrank_prod, finrank_fin_fun, finrank_self, finrank_fin_fun]
    omega
  set Φs : TangentBundle (manifoldModel (n + 1)) V × ℝ ≃ₜ V × ((Fin (n + 1) → ℝ) × ℝ) :=
    (Φ.prodCongr (Homeomorph.refl ℝ)).trans (Homeomorph.prodAssoc V (Fin (n + 1) → ℝ) ℝ)
    with hΦs
  have hΦsl : ∀ w : V, IsLinearMap ℝ fun v : (Fin (n + 1) → ℝ) × ℝ =>
      (Φs (⟨w, v.1⟩, v.2)).2 := by
    intro w
    constructor
    · intro a b
      exact Prod.ext ((hΦl w).map_add a.1 b.1) rfl
    · intro r a
      exact Prod.ext ((hΦl w).map_smul r a.1) rfl
  obtain ⟨B₀, hB₀⟩ := hasFrame_normalProjection (manifoldModel (n + 1)) hjs hji (k := k)
    (by rw [finrank_fin_fun]; omega) hFr Φs (fun v => hΦ v.1) hΦsl
  set Tk : (Fin k → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm with hTk
  set P := normalProjection (manifoldModel (n + 1)) j with hP
  set Pn : V → (Fin N → ℝ) × ℝ →L[ℝ] (Fin N → ℝ) × ℝ := fun w =>
    (T : F →L[ℝ] (Fin N → ℝ) × ℝ).comp ((P w).comp (T.symm : (Fin N → ℝ) × ℝ →L[ℝ] F)) with hPn
  set B : V → (Fin k → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ := fun w =>
    (T : F →L[ℝ] (Fin N → ℝ) × ℝ).comp ((B₀ w).comp (Tk : (Fin k → ℝ) →L[ℝ] _)) with hB
  have hBc : Continuous B := continuous_const.clm_comp (hB₀.continuous.clm_comp continuous_const)
  have hPB : ∀ w v, Pn w (B w v) = B w v := by
    intro w v
    have h : B₀ w (Tk v) ∈ range (P w) := hB₀.range_eq w ▸ mem_range_self _
    obtain ⟨a, ha⟩ := h
    change T (P w (T.symm (T (B₀ w (Tk v))))) = T (B₀ w (Tk v))
    rw [T.symm_apply_apply, ← ha]
    exact congrArg T (DFunLike.congr_fun (normalProjection_idem _ hji w) a)
  have hPdf : ∀ w (z : TangentSpace (manifoldModel (n + 1)) w),
      Pn w (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) f w z) = 0 := by
    intro w z
    change T (P w (T.symm _)) = 0
    rw [← hTf]
    exact (congrArg T (normalProjection_mfderiv _ hji w z)).trans (map_zero T)
  obtain ⟨C, hC0, hC⟩ : ∃ C > (0 : ℝ), ∀ w u, ‖Pn w u‖ ≤ C * ‖u‖ := by
    have hPc : Continuous Pn := continuous_const.clm_comp
      ((continuous_normalProjection _ hjs hji).clm_comp continuous_const)
    obtain ⟨C, hC⟩ := (isCompact_range hPc).isBounded.exists_norm_le
    refine ⟨max C 1, lt_max_of_lt_right one_pos, fun w u => ?_⟩
    exact (Pn w).le_of_opNorm_le ((hC _ (mem_range_self w)).trans (le_max_left _ _)) u
  obtain ⟨cl, hcl0, hlow⟩ : ∃ cl > (0 : ℝ), ∀ w v, cl * ‖v‖ ≤ ‖B w v‖ := by
    obtain ⟨κ, hκ, h⟩ := exists_normal_lower_bound
      (V := EuclideanSpace ℝ (Fin k)) (F := F)
      (Q := fun _ : V => ContinuousLinearMap.id ℝ _) (L := B₀) continuous_const hB₀.continuous
      fun w u _ hu => (injective_iff_map_eq_zero (B₀ w)).mp (hB₀.injective w) u hu
    have hinj : ∀ w, Injective (B w) := fun w =>
      T.injective.comp ((hB₀.injective w).comp Tk.injective)
    obtain ⟨κ', hκ', h'⟩ := exists_normal_lower_bound (V := Fin k → ℝ) (F := (Fin N → ℝ) × ℝ)
      (Q := fun _ : V => ContinuousLinearMap.id ℝ _) (L := B) continuous_const hBc
      fun w u _ hu => (injective_iff_map_eq_zero (B w)).mp (hinj w) u hu
    exact ⟨2 * κ', mul_pos two_pos hκ', fun w v => h' w v rfl⟩
  have hhor : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < δ → ∀ v, (B (c (x, s)) v).2 = 0 := by
    have key : ∀ x (s : EuclideanHalfSpace 1), 0 < s.1 0 → s.1 0 < δ →
        ∀ v, (B (c (x, s)) v).2 = 0 := by
      intro x s hs0 hs v
      have hfd' : (fun p => f (c p)) =ᶠ[𝓝 (x, s)]
          fun p : M.space × EuclideanHalfSpace 1 => (j₀ p.1, p.2.1 0) := by
        have h : ∀ᶠ p : M.space × EuclideanHalfSpace 1 in 𝓝 (x, s), p.2.1 0 < δ :=
          (continuous_height.comp continuous_snd).continuousAt.eventually_lt_const hs
        filter_upwards [h] with p hp
        exact hfc p.1 p.2 hp.le
      obtain ⟨z, hz⟩ : ∃ z : TangentSpace (manifoldModel (n + 1)) (c (x, s)),
          mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) f (c (x, s)) z = (0, 1) := by
        set D : (Fin n → ℝ) × EuclideanSpace ℝ (Fin 1) →L[ℝ] (Fin N → ℝ) × ℝ :=
          mfderiv ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ)
            (fun p : M.space × EuclideanHalfSpace 1 => (j₀ p.1, p.2.1 0)) (x, s) with hD
        have hheight : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ)
            (fun t : EuclideanHalfSpace 1 => t.1 0) s :=
          (contMDiff_halfLineCoordinate s).mdifferentiableAt h1
        set L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
          mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : EuclideanHalfSpace 1 => t.1 0) s with hL
        have hLi : Injective L := (injective_iff_map_eq_zero L).2 fun a ha =>
          mfderiv_height_injective s a ha
        have hLs : Surjective L :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (by rw [finrank_euclideanSpace_fin, finrank_self]) (f := L.toLinearMap)).1 hLi
        obtain ⟨a, ha⟩ := hLs 1
        have hj0 : MDifferentiableAt (closedModel n) 𝓘(ℝ, Fin N → ℝ) j₀ x :=
          (hj x).mdifferentiableAt h1
        set g₀ : M.space × EuclideanHalfSpace 1 → (Fin N → ℝ) × ℝ :=
          fun p => (j₀ p.1, p.2.1 0) with hg₀
        have h2 : MDifferentiableAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, Fin N → ℝ)
            (fun p : M.space × EuclideanHalfSpace 1 => j₀ p.1) (x, s) :=
          hj0.comp (x, s) mdifferentiableAt_fst
        have h3 : MDifferentiableAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
            (fun p : M.space × EuclideanHalfSpace 1 => p.2.1 0) (x, s) :=
          hheight.comp (x, s) mdifferentiableAt_snd
        have h4 : MDifferentiableAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) g₀
            (x, s) := h2.prodMk_space h3
        have h5 := mfderiv_comp (I' := closedModel n) (x, s) (g := j₀) (f := Prod.fst) hj0
          (mdifferentiableAt_fst : MDifferentiableAt ((closedModel n).prod (𝓡∂ 1)) (closedModel n)
            (Prod.fst : M.space × EuclideanHalfSpace 1 → M.space) (x, s))
        have h6 := mfderiv_comp (I' := 𝓡∂ 1) (x, s) (g := fun t : EuclideanHalfSpace 1 => t.1 0)
          (f := Prod.snd) hheight
          (mdifferentiableAt_snd : MDifferentiableAt ((closedModel n).prod (𝓡∂ 1)) (𝓡∂ 1)
            (Prod.snd : M.space × EuclideanHalfSpace 1 → EuclideanHalfSpace 1) (x, s))
        have hfst := mfderiv_comp (I' := 𝓘(ℝ, (Fin N → ℝ) × ℝ)) (x, s)
          (g := ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ) (f := g₀)
          (ContinuousLinearMap.fst ℝ (Fin N → ℝ) ℝ).differentiableAt.mdifferentiableAt h4
        have hsnd := mfderiv_comp (I' := 𝓘(ℝ, (Fin N → ℝ) × ℝ)) (x, s)
          (g := ContinuousLinearMap.snd ℝ (Fin N → ℝ) ℝ) (f := g₀)
          (ContinuousLinearMap.snd ℝ (Fin N → ℝ) ℝ).differentiableAt.mdifferentiableAt h4
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hfst hsnd
        have hDa : D (0, a) = (0, 1) := by
          refine Prod.ext ?_ ?_
          · refine (DFunLike.congr_fun hfst (0, a)).symm.trans ((DFunLike.congr_fun h5 (0, a)).trans ?_)
            rw [mfderiv_fst]
            exact map_zero (mfderiv (closedModel n) 𝓘(ℝ, Fin N → ℝ) j₀ x)
          · refine (DFunLike.congr_fun hsnd (0, a)).symm.trans ((DFunLike.congr_fun h6 (0, a)).trans ?_)
            rw [mfderiv_snd]
            exact ha
        have h7 := mfderiv_comp (I' := manifoldModel (n + 1)) (x, s) (g := f) (f := c)
          ((hfs _).mdifferentiableAt h1) ((hc.isLocalDiffeomorph.contMDiff _).mdifferentiableAt h1)
        refine ⟨mfderiv ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) c (x, s) (0, a),
          (DFunLike.congr_fun h7 (0, a)).symm.trans ?_⟩
        exact (DFunLike.congr_fun hfd'.mfderiv_eq (0, a)).trans hDa
      have h := normalProjection_mfderiv (manifoldModel (n + 1)) hji (c (x, s)) z
      change P (c (x, s)) (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j (c (x, s)) z) = 0 at h
      rw [hTf, hz] at h
      have h2 : ⟪B₀ (c (x, s)) (Tk v), T.symm (0, 1)⟫ = 0 := by
        have hm : B₀ (c (x, s)) (Tk v) ∈ range (P (c (x, s))) :=
          hB₀.range_eq _ ▸ mem_range_self _
        obtain ⟨a, ha⟩ := hm
        rw [← ha]
        set D' := derivativeMap (manifoldModel (n + 1)) j (c (x, s)) with hD'
        have e : P (c (x, s)) = (LinearMap.range D'.toLinearMap)ᗮ.starProjection := by
          rw [Submodule.starProjection_orthogonal,
            starProjection_range_eq (injective_derivativeMap _ hji (c (x, s)))]
          rfl
        have e' := h
        rw [e] at e' ⊢
        rw [Submodule.inner_starProjection_left_eq_right, e', inner_zero_right]
      rw [hinner] at h2
      exact h2
    intro x s hs v
    rcases eq_or_lt_of_le (show 0 ≤ s.1 0 from s.2) with h0 | h0
    swap
    · exact key x s h0 hs v
    have hcont : Continuous fun t : ℝ => (B (c (x, halfLine (max t 0) (le_max_right _ _))) v).2 :=
      continuous_snd.comp ((hBc.comp (hc.isOpenEmbedding.continuous.comp
        (continuous_const.prodMk continuous_halfLine_max))).clm_apply continuous_const)
    have hzero : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (B (c (x, halfLine (max t 0) (le_max_right _ _))) v).2 = 0 := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
      have e : max t 0 = t := max_eq_left ht.1.le
      refine key x _ ?_ ?_ v
      · change 0 < max t 0
        rw [e]
        exact ht.1
      · change max t 0 < δ
        rw [e]
        exact ht.2
    have hlim := tendsto_nhds_unique_of_eventuallyEq
      (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds hzero
    have es : halfLine (max 0 0) (le_max_right _ _) = s := by
      have e : max (s.1 0) 0 = max (0 : ℝ) 0 := by rw [← h0]
      rw [← halfLine_max_coordinate s]
      exact (Subtype.ext (congrArg timeCoordinate e)).symm
    rw [es] at hlim
    exact hlim
  exact ⟨Pn, B, C, cl, hBc, hC0, hcl0, hC, hlow, hPB, hPdf, hhor⟩

end Framed

end Novikov.HomotopySphere
