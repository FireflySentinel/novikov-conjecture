module

public import Novikov.SmoothCobordism.HandleSlide.Point
public import Novikov.SmoothCobordism.Whitney.IsotopyOps
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

theorem exists_chart_immersion {m n : ℕ} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [TopologicalSpace N]
    [ChartedSpace (Fin n → ℝ) N] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N] {S : M → N}
    (hS : ContMDiff (𝓡 m) 𝓘(ℝ, Fin n → ℝ) ∞ S) (x : M)
    (hd : Injective (mfderiv (𝓡 m) 𝓘(ℝ, Fin n → ℝ) S x)) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin m))), IsOpen U ∧ chartAt (EuclideanSpace ℝ (Fin m)) x x ∈ U ∧
      U ⊆ (chartAt (EuclideanSpace ℝ (Fin m)) x).target ∧
      (∀ u ∈ U, S ((chartAt (EuclideanSpace ℝ (Fin m)) x).symm u) ∈
        (chartAt (Fin n → ℝ) (S x)).source) ∧
      ContDiffOn ℝ ∞ (fun u => chartAt (Fin n → ℝ) (S x)
        (S ((chartAt (EuclideanSpace ℝ (Fin m)) x).symm u))) U ∧
      Injective (fderiv ℝ (fun u => chartAt (Fin n → ℝ) (S x)
        (S ((chartAt (EuclideanSpace ℝ (Fin m)) x).symm u)))
        (chartAt (EuclideanSpace ℝ (Fin m)) x x)) := by
  set ψ := chartAt (EuclideanSpace ℝ (Fin m)) x with hψ
  set φ := chartAt (Fin n → ℝ) (S x) with hφ
  set U : Set (EuclideanSpace ℝ (Fin m)) := ψ.target ∩ ψ.symm ⁻¹' (S ⁻¹' φ.source) with hU
  have hUo : IsOpen U :=
    ψ.symm.isOpen_inter_preimage (φ.open_source.preimage hS.continuous)
  have hx : ψ x ∈ U := by
    refine ⟨mem_chart_target _ x, ?_⟩
    change S (ψ.symm (ψ x)) ∈ φ.source
    rw [ψ.left_inv (mem_chart_source _ x)]
    exact mem_chart_source _ _
  have hψs : ContMDiffOn (𝓡 m) (𝓡 m) ∞ ψ.symm ψ.target := contMDiffOn_chart_symm
  have hφs : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ φ φ.source := contMDiffOn_chart
  have hF : ContMDiffOn (𝓡 m) 𝓘(ℝ, Fin n → ℝ) ∞ (fun u => φ (S (ψ.symm u))) U :=
    hφs.comp (hS.comp_contMDiffOn (hψs.mono inter_subset_left)) fun u hu => hu.2
  have hFd : ContDiffOn ℝ ∞ (fun u => φ (S (ψ.symm u))) U := hF.contDiffOn
  refine ⟨U, hUo, hx, inter_subset_left, fun u hu => hu.2, hFd, ?_⟩
  have hψx : ψ.symm (ψ x) = x := ψ.left_inv (mem_chart_source _ x)
  have h1 : MDifferentiableAt (𝓡 m) (𝓡 m) ψ.symm (ψ x) :=
    (hψs.contMDiffAt (ψ.open_target.mem_nhds (mem_chart_target _ x))).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 m) 𝓘(ℝ, Fin n → ℝ) S (ψ.symm (ψ x)) :=
    hS.mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ (S (ψ.symm (ψ x))) := by
    rw [hψx]
    exact (hφs.contMDiffAt (φ.open_source.mem_nhds (mem_chart_source _ _))).mdifferentiableAt
      (by simp)
  have h4 := mfderiv_comp (I := 𝓡 m) (I' := 𝓡 m) (I'' := 𝓘(ℝ, Fin n → ℝ)) (ψ x)
    (g := S) (f := ψ.symm) h2 h1
  have h5 := mfderiv_comp (I := 𝓡 m) (I' := 𝓘(ℝ, Fin n → ℝ)) (I'' := 𝓘(ℝ, Fin n → ℝ)) (ψ x)
    (g := φ) (f := fun u => S (ψ.symm u)) h3 (h2.comp (ψ x) h1)
  have i1 : Injective (mfderiv (𝓡 m) (𝓡 m) ψ.symm (ψ x)) :=
    Whitney.mfderiv_chart_symm_injective x
  have i2 : Injective (mfderiv (𝓡 m) 𝓘(ℝ, Fin n → ℝ) S (ψ.symm (ψ x))) := by
    rw [hψx]
    exact hd
  have i3 : Injective (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ (S (ψ.symm (ψ x)))) := by
    rw [hψx]
    exact (mdifferentiable_chart (I := 𝓘(ℝ, Fin n → ℝ)) (S x)).mfderiv_injective
      (mem_chart_source _ _)
  have h6 : mfderiv (𝓡 m) 𝓘(ℝ, Fin n → ℝ) (fun u => φ (S (ψ.symm u))) (ψ x) =
      fderiv ℝ (fun u => φ (S (ψ.symm u))) (ψ x) := mfderiv_eq_fderiv
  intro a b e
  refine i1 (i2 (i3 ?_))
  have key : ∀ w, fderiv ℝ (fun u => φ (S (ψ.symm u))) (ψ x) w =
      mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ (S (ψ.symm (ψ x)))
        (mfderiv (𝓡 m) 𝓘(ℝ, Fin n → ℝ) S (ψ.symm (ψ x))
          (mfderiv (𝓡 m) (𝓡 m) ψ.symm (ψ x) w)) := by
    intro w
    rw [← h6]
    refine (DFunLike.congr_fun h5 w).trans ?_
    exact congrArg (mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ (S (ψ.symm (ψ x))))
      (DFunLike.congr_fun h4 w)
  exact (key a).symm.trans (e.trans (key b))

theorem exists_notMem_of_immersion {m n : ℕ} {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [Nonempty M]
    [TopologicalSpace N] [ChartedSpace (Fin n → ℝ) N] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N]
    {S : M → N} (hS : ContMDiff (𝓡 m) 𝓘(ℝ, Fin n → ℝ) ∞ S)
    (hd : ∀ x, Injective (mfderiv (𝓡 m) 𝓘(ℝ, Fin n → ℝ) S x)) {ι : Type*} [Finite ι]
    {d : ι → ℕ} (hdm : ∀ i, d i < m) (r : ∀ i, EuclideanSpace ℝ (Fin (d i)) → N)
    (W : ∀ i, Set (EuclideanSpace ℝ (Fin (d i)))) (hW : ∀ i, IsOpen (W i))
    (hr : ∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (d i))) 𝓘(ℝ, Fin n → ℝ) ∞ (r i) (W i)) :
    ∃ x, ∀ i, S x ∉ r i '' W i := by
  by_contra hcon
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨U, hUo, hxU, hUt, hUs, hFs, hFi⟩ := exists_chart_immersion hS x (hd x)
  set ψ := chartAt (EuclideanSpace ℝ (Fin m)) x with hψ
  set φ := chartAt (Fin n → ℝ) (S x) with hφ
  set F : EuclideanSpace ℝ (Fin m) → (Fin n → ℝ) := fun u => φ (S (ψ.symm u)) with hF
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective
    (fderiv ℝ F (ψ x)).toLinearMap (LinearMap.ker_eq_bot.2 hFi)
  set Q : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m) := LinearMap.toContinuousLinearMap P with hQ
  have hstrict : HasStrictFDerivAt F (fderiv ℝ F (ψ x)) (ψ x) :=
    (hFs.contDiffAt (hUo.mem_nhds hxU)).hasStrictFDerivAt (by simp)
  have hG : HasStrictFDerivAt (Q ∘ F) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))
      (ψ x) := by
    refine (Q.hasStrictFDerivAt.comp (ψ x) hstrict).congr_fderiv ?_
    ext1 w
    exact LinearMap.congr_fun hP w
  have hmap := hG.map_nhds_eq_of_surj (by
    rw [LinearMap.range_eq_top]
    exact surjective_id)
  have hint : (interior ((Q ∘ F) '' U)).Nonempty := by
    refine ⟨(Q ∘ F) (ψ x), mem_interior_iff_mem_nhds.2 ?_⟩
    rw [← hmap]
    exact image_mem_map (hUo.mem_nhds hxU)
  have h1 : (m : ENNReal) ≤ dimH (F '' U) := by
    have h2 := Real.dimH_of_nonempty_interior hint
    rw [finrank_euclideanSpace_fin] at h2
    rw [← h2, image_comp]
    exact Q.lipschitzWith.dimH_image_le _
  have hsub : F '' U ⊆ ⋃ i, (fun v => φ (r i v)) '' (W i ∩ r i ⁻¹' φ.source) := by
    rintro _ ⟨u, hu, rfl⟩
    have h : ∃ i, S (ψ.symm u) ∈ r i '' W i := by
      by_contra h
      exact hcon ⟨ψ.symm u, fun i hi => h ⟨i, hi⟩⟩
    obtain ⟨i, v, hv, e⟩ := h
    refine mem_iUnion.2 ⟨i, v, ⟨hv, ?_⟩, ?_⟩
    · rw [mem_preimage, e]
      exact hUs u hu
    · change φ (r i v) = φ (S (ψ.symm u))
      rw [e]
  have hdimi : ∀ i, dimH ((fun v => φ (r i v)) '' (W i ∩ r i ⁻¹' φ.source)) ≤ (d i : ENNReal) := by
    intro i
    have ho : IsOpen (W i ∩ r i ⁻¹' φ.source) :=
      (hr i).continuousOn.isOpen_inter_preimage (hW i) φ.open_source
    refine HandleSlide.dimH_image_le_of_contMDiffOn ho ?_
    exact (contMDiffOn_chart (I := 𝓘(ℝ, Fin n → ℝ))).comp ((hr i).mono inter_subset_left)
      fun v hv => hv.2
  have : Nonempty (EuclideanSpace ℝ (Fin m)) := ⟨0⟩
  have hm : 0 < m ∨ m = 0 := by omega
  have h3 : dimH (F '' U) < (m : ENNReal) := by
    have hle := dimH_mono hsub
    rw [dimH_iUnion] at hle
    cases isEmpty_or_nonempty ι
    · rw [iSup_of_empty] at hle
      have h4 : F '' U = ∅ := by
        refine eq_empty_of_forall_notMem fun y hy => ?_
        obtain ⟨i, -⟩ := mem_iUnion.1 (hsub hy)
        exact IsEmpty.false i
      exact ((show (F '' U).Nonempty from ⟨_, mem_image_of_mem F hxU⟩).ne_empty h4).elim
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_max d
      refine lt_of_le_of_lt (hle.trans (iSup_le fun i => (hdimi i).trans ?_))
        (show (d i₀ : ENNReal) < m by exact_mod_cast hdm i₀)
      exact_mod_cast hi₀ i
  exact absurd h1 (not_le.2 h3)

theorem exists_transverse_arc {m n : ℕ} (hmn : n = m + 1) {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [CompactSpace M]
    [TopologicalSpace N] [T2Space N] [ChartedSpace (Fin n → ℝ) N]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ N] {S : M → N} (hS : ContMDiff (𝓡 m) 𝓘(ℝ, Fin n → ℝ) ∞ S)
    (hSi : Injective S) (s₀ : M) (hd : Injective (mfderiv (𝓡 m) 𝓘(ℝ, Fin n → ℝ) S s₀)) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧
      (∀ᶠ t : ℝ in 𝓝 0, t ≠ 0 →
        (chartAt (Fin n → ℝ) (S s₀)).symm (chartAt (Fin n → ℝ) (S s₀) (S s₀) + t • v) ∉ range S) ∧
      ∀ {l : ℕ} {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin l)) P]
        (γ : P → N) (θ : P) (w : EuclideanSpace ℝ (Fin l)) (a : ℝ), a ≠ 0 →
        MDifferentiableAt (𝓡 l) 𝓘(ℝ, Fin n → ℝ) γ θ → γ θ = S s₀ →
        mfderiv (𝓡 l) 𝓘(ℝ, Fin n → ℝ) (fun q => chartAt (Fin n → ℝ) (S s₀) (γ q)) θ w = a • v →
        LinearMap.range (show EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin n → ℝ) from
            mfderiv (𝓡 m) 𝓘(ℝ, Fin n → ℝ) S s₀).toLinearMap ⊔
          LinearMap.range (show EuclideanSpace ℝ (Fin l) →L[ℝ] (Fin n → ℝ) from
            mfderiv (𝓡 l) 𝓘(ℝ, Fin n → ℝ) γ θ).toLinearMap = ⊤ := by
  obtain ⟨U, hUo, hxU, hUt, hUs, hFs, hFi⟩ := exists_chart_immersion hS s₀ hd
  set ψ := chartAt (EuclideanSpace ℝ (Fin m)) s₀ with hψ
  set φ := chartAt (Fin n → ℝ) (S s₀) with hφ
  set F : EuclideanSpace ℝ (Fin m) → (Fin n → ℝ) := fun u => φ (S (ψ.symm u)) with hF
  set D : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin n → ℝ) := fderiv ℝ F (ψ s₀) with hD
  have hne : LinearMap.range D.toLinearMap ≠ ⊤ := by
    intro h
    have h1 := LinearMap.finrank_range_le D.toLinearMap
    rw [h, finrank_top, finrank_fin_fun, finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨v, -, hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.2 hne)
  have hv0 : v ≠ 0 := fun h => hv (h ▸ zero_mem _)
  have hψs₀ : ψ.symm (ψ s₀) = s₀ := ψ.left_inv (mem_chart_source _ s₀)
  have hF0 : F (ψ s₀) = φ (S s₀) := by
    change φ (S (ψ.symm (ψ s₀))) = φ (S s₀)
    rw [hψs₀]
  set Φ : EuclideanSpace ℝ (Fin m) × ℝ → (Fin n → ℝ) := fun z => F z.1 - (φ (S s₀) + z.2 • v)
    with hΦ
  set DΦ : EuclideanSpace ℝ (Fin m) × ℝ →L[ℝ] (Fin n → ℝ) :=
    D.comp (ContinuousLinearMap.fst ℝ _ _) - (ContinuousLinearMap.snd ℝ _ _).smulRight v with hDΦ
  have hstrict : HasStrictFDerivAt F D (ψ s₀) :=
    (hFs.contDiffAt (hUo.mem_nhds hxU)).hasStrictFDerivAt (by simp)
  have hΦs : HasStrictFDerivAt Φ DΦ (ψ s₀, 0) := by
    have h1 : HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin m) × ℝ => F z.1)
        (D.comp (ContinuousLinearMap.fst ℝ _ _)) (ψ s₀, 0) :=
      HasStrictFDerivAt.comp (g := F) (f := Prod.fst) (ψ s₀, (0 : ℝ)) hstrict hasStrictFDerivAt_fst
    have h2 : HasStrictFDerivAt (fun z : EuclideanSpace ℝ (Fin m) × ℝ => φ (S s₀) + z.2 • v)
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).smulRight v) (ψ s₀, 0) :=
      (((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin m)) ℝ).smulRight v).hasStrictFDerivAt
        ).const_add (φ (S s₀))
    exact h1.sub h2
  have hinj : Injective DΦ := by
    refine (injective_iff_map_eq_zero DΦ).2 fun z hz => ?_
    have hz' : D z.1 = z.2 • v := sub_eq_zero.1 hz
    have h2 : z.2 = 0 := by
      by_contra h
      apply hv
      refine ⟨z.2⁻¹ • z.1, ?_⟩
      change D (z.2⁻¹ • z.1) = v
      rw [map_smul, hz', inv_smul_smul₀ h]
    rw [h2, zero_smul] at hz'
    exact Prod.ext (hFi (hz'.trans (map_zero D).symm)) h2
  have hsurj : Surjective DΦ := by
    have hfr : finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ) = finrank ℝ (Fin n → ℝ) := by
      rw [finrank_prod, finrank_euclideanSpace_fin, finrank_self, finrank_fin_fun, hmn]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr
      (f := DΦ.toLinearMap)).1 hinj
  set E := (LinearEquiv.ofBijective DΦ.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv with hE
  have hΦe : HasStrictFDerivAt Φ (E : EuclideanSpace ℝ (Fin m) × ℝ →L[ℝ] (Fin n → ℝ))
      (ψ s₀, 0) := by
    exact hΦs.congr_fderiv (ContinuousLinearMap.ext fun z => rfl)
  set H := hΦe.toOpenPartialHomeomorph Φ with hH
  have hHs : (ψ s₀, (0 : ℝ)) ∈ H.source := hΦe.mem_toOpenPartialHomeomorph_source
  refine ⟨v, hv0, ?_, ?_⟩
  · have hemb : IsEmbedding S := (hS.continuous.isClosedEmbedding hSi).isEmbedding
    have hev : ∀ᶠ z : EuclideanSpace ℝ (Fin m) × ℝ in 𝓝 (ψ s₀, 0), z ∈ H.source :=
      H.open_source.mem_nhds hHs
    rw [nhds_prod_eq, eventually_prod_iff] at hev
    obtain ⟨p, hp, q, hq, hpq⟩ := hev
    have hA : {s | s ∈ ψ.source ∧ p (ψ s)} ∈ 𝓝 s₀ := by
      have h1 : ∀ᶠ s in 𝓝 s₀, s ∈ ψ.source := ψ.open_source.mem_nhds (mem_chart_source _ s₀)
      exact h1.and ((ψ.continuousAt (mem_chart_source _ s₀)).eventually hp)
    rw [hemb.nhds_eq_comap, mem_comap] at hA
    obtain ⟨B, hB, hBA⟩ := hA
    have htgt : φ (S s₀) ∈ φ.target := mem_chart_target _ _
    have harc : ContinuousAt (fun t : ℝ => φ.symm (φ (S s₀) + t • v)) 0 := by
      have h1 : ContinuousAt (fun t : ℝ => φ (S s₀) + t • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      refine ContinuousAt.comp (g := φ.symm) ?_ h1
      simp only [zero_smul, add_zero]
      exact φ.continuousAt_symm htgt
    have harc0 : φ.symm (φ (S s₀) + (0 : ℝ) • v) = S s₀ := by
      rw [zero_smul, add_zero]
      exact φ.left_inv (mem_chart_source _ _)
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, φ.symm (φ (S s₀) + t • v) ∈ B :=
      harc.eventually (show B ∈ 𝓝 (φ.symm (φ (S s₀) + (0 : ℝ) • v)) by rw [harc0]; exact hB)
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, φ (S s₀) + t • v ∈ φ.target := by
      have h3 : ContinuousAt (fun t : ℝ => φ (S s₀) + t • v) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      exact h3.eventually (φ.open_target.mem_nhds (by simpa using htgt))
    filter_upwards [h1, h2, hq] with t ht ht' htq ht0 ⟨s, hs⟩
    have hsA : s ∈ ψ.source ∧ p (ψ s) := hBA (show S s ∈ B from hs ▸ ht)
    have hsH : (ψ s, t) ∈ H.source := hpq hsA.2 htq
    have hΦ0 : H (ψ s₀, 0) = 0 := by
      change F (ψ s₀) - (φ (S s₀) + (0 : ℝ) • v) = 0
      rw [hF0, zero_smul, add_zero, sub_self]
    have hΦt : H (ψ s, t) = 0 := by
      change φ (S (ψ.symm (ψ s))) - (φ (S s₀) + t • v) = 0
      rw [ψ.left_inv hsA.1, hs, φ.right_inv ht', sub_self]
    have e := H.injOn hsH hHs (hΦt.trans hΦ0.symm)
    exact ht0 (congrArg Prod.snd e)
  · intro l P _ _ γ θ w a ha hγ hγθ hw
    rw [Submodule.eq_top_iff']
    intro u
    have hφd : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ (S s₀) :=
      (mdifferentiable_chart (I := 𝓘(ℝ, Fin n → ℝ)) (S s₀)).mdifferentiableAt
        (mem_chart_source _ _)
    set Dφ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ (S s₀) with hDφ
    have hDφi : Injective Dφ :=
      (mdifferentiable_chart (I := 𝓘(ℝ, Fin n → ℝ)) (S s₀)).mfderiv_injective
        (mem_chart_source _ _)
    set Dγ : EuclideanSpace ℝ (Fin l) →L[ℝ] (Fin n → ℝ) :=
      mfderiv (𝓡 l) 𝓘(ℝ, Fin n → ℝ) γ θ with hDγ
    set DS : EuclideanSpace ℝ (Fin m) →L[ℝ] (Fin n → ℝ) :=
      mfderiv (𝓡 m) 𝓘(ℝ, Fin n → ℝ) S s₀ with hDS
    have hγw : Dφ (Dγ w) = a • v := by
      have h1 := mfderiv_comp (I := 𝓡 l) (I' := 𝓘(ℝ, Fin n → ℝ)) (I'' := 𝓘(ℝ, Fin n → ℝ)) θ
        (g := φ) (f := γ) (hγθ ▸ hφd) hγ
      rw [hγθ] at h1
      exact (DFunLike.congr_fun h1 w).symm.trans hw
    have hψsd : MDifferentiableAt (𝓡 m) (𝓡 m) ψ.symm (ψ s₀) :=
      (mdifferentiable_chart (I := 𝓡 m) s₀).symm.mdifferentiableAt (mem_chart_target _ s₀)
    have hSd : MDifferentiableAt (𝓡 m) 𝓘(ℝ, Fin n → ℝ) S s₀ := hS.mdifferentiableAt (by simp)
    have hDF : ∀ z, ∃ z', D z = Dφ (DS z') := by
      intro z
      have h2 : MDifferentiableAt (𝓡 m) 𝓘(ℝ, Fin n → ℝ) S (ψ.symm (ψ s₀)) :=
        hS.mdifferentiableAt (by simp)
      have h3 : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) φ (S (ψ.symm (ψ s₀))) := by
        rw [hψs₀]
        exact hφd
      have h4 := mfderiv_comp (I := 𝓡 m) (I' := 𝓡 m) (I'' := 𝓘(ℝ, Fin n → ℝ)) (ψ s₀)
        (g := S) (f := ψ.symm) h2 hψsd
      have h5 := mfderiv_comp (I := 𝓡 m) (I' := 𝓘(ℝ, Fin n → ℝ)) (I'' := 𝓘(ℝ, Fin n → ℝ))
        (ψ s₀) (g := φ) (f := fun u => S (ψ.symm u)) h3 (h2.comp (ψ s₀) hψsd)
      rw [hψs₀] at h4 h5
      refine ⟨mfderiv (𝓡 m) (𝓡 m) ψ.symm (ψ s₀) z, ?_⟩
      have h6 : mfderiv (𝓡 m) 𝓘(ℝ, Fin n → ℝ) F (ψ s₀) = D := mfderiv_eq_fderiv
      rw [← h6]
      exact (DFunLike.congr_fun h5 z).trans (congrArg Dφ (DFunLike.congr_fun h4 z))
    have hsup : LinearMap.range D.toLinearMap ⊔ Submodule.span ℝ {v} = ⊤ := by
      have h1 := LinearMap.finrank_range_of_inj (f := D.toLinearMap) hFi
      rw [finrank_euclideanSpace_fin] at h1
      have hlt : LinearMap.range D.toLinearMap <
          LinearMap.range D.toLinearMap ⊔ Submodule.span ℝ {v} :=
        lt_of_le_of_ne le_sup_left fun e =>
          hv (e ▸ le_sup_right (a := LinearMap.range D.toLinearMap)
            (Submodule.mem_span_singleton_self v))
      have h2 := Submodule.finrank_lt_finrank_of_lt hlt
      rw [h1] at h2
      have h4 := Submodule.finrank_le (LinearMap.range D.toLinearMap ⊔ Submodule.span ℝ {v})
      refine Submodule.eq_top_of_finrank_eq (le_antisymm h4 ?_)
      rw [finrank_fin_fun]
      omega
    have hu : Dφ u ∈ LinearMap.range D.toLinearMap ⊔ Submodule.span ℝ {v} := by
      rw [hsup]
      trivial
    obtain ⟨y, ⟨z, hz⟩, y', hy', e⟩ := Submodule.mem_sup.1 hu
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy'
    obtain ⟨z', hz'⟩ := hDF z
    have hu' : u = DS z' + (t / a) • Dγ w := by
      refine hDφi ?_
      rw [map_add, map_smul, hγw, ← e, ← hz, smul_smul, div_mul_cancel₀ _ ha]
      exact congrArg (· + t • v) hz'
    rw [hu']
    exact Submodule.add_mem_sup ⟨z', rfl⟩ (Submodule.smul_mem _ _ ⟨w, rfl⟩)

end Novikov.SmoothCobordism.Slide
