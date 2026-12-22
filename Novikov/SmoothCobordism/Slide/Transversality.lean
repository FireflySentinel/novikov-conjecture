module

public import Novikov.SmoothCobordism.Whitney.Statements
public import Novikov.SmoothCobordism.Whitney.AmbientIsotopy
public import Novikov.SmoothCobordism.Whitney.GlobalFlow
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Module Metric MeasureTheory
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

universe u

theorem exists_push_flow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) (x₀ : E) (hx₀ : ‖x₀‖ < ε / 4) :
    ∃ Φ : E → ℝ → E, ContDiff ℝ ∞ (uncurry Φ) ∧ (∀ v, Φ v 0 = v) ∧
      (∀ v s t, Φ (Φ v s) t = Φ v (s + t)) ∧ (∀ v t, ε / 2 ≤ ‖v‖ → Φ v t = v) ∧ Φ 0 1 = x₀ := by
  let χ : ContDiffBump (0 : E) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  let g : E → E := fun v => χ v • x₀
  have hg : ContDiff ℝ ∞ g := χ.contDiff.smul contDiff_const
  have hgc : HasCompactSupport g := χ.hasCompactSupport.smul_right
  obtain ⟨Φ, hΦ, h0, hode⟩ := Whitney.exists_global_flow hg hgc
  obtain ⟨K, hK⟩ := (hg.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).lipschitzWith_of_hasCompactSupport
    hgc one_ne_zero
  have huniv : ∀ {α β : ℝ → E} (t₀ : ℝ), α t₀ = β t₀ → (∀ t, HasDerivAt α (g (α t)) t) →
      (∀ t, HasDerivAt β (g (β t)) t) → α = β := by
    intro α β t₀ h ha hb
    exact ODE_solution_unique_univ (v := fun _ => g) (s := fun _ => univ) (K := K)
      (fun _ => hK.lipschitzOnWith) (fun t => ⟨ha t, mem_univ _⟩) (fun t => ⟨hb t, mem_univ _⟩) h
  refine ⟨Φ, hΦ, h0, fun v s t => ?_, fun v t hv => ?_, ?_⟩
  · have h : (fun t => Φ (Φ v s) t) = fun t => Φ v (s + t) :=
      huniv 0 (by rw [h0, add_zero]) (fun t => hode _ t) fun t =>
        (hode v (s + t)).comp_const_add s t
    exact congrFun h t
  · have hzero : g v = 0 := by
      have : χ v = 0 := χ.zero_of_le_dist (by simpa using hv)
      simp [g, this]
    have h : (fun t => Φ v t) = fun _ => v :=
      huniv 0 (h0 v) (fun t => hode v t) fun t => by
        rw [hzero]
        exact hasDerivAt_const t v
    exact congrFun h t
  · have h : EqOn (fun t => Φ 0 t) (fun t : ℝ => t • x₀) (Icc 0 1) := by
      refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => g) (s := fun _ => univ) (K := K)
        (fun _ _ => hK.lipschitzOnWith)
        (hΦ.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun t _ => (hode 0 t).hasDerivWithinAt) (fun _ _ => mem_univ _)
        (continuous_id.smul continuous_const).continuousOn (fun t ht => ?_)
        (fun _ _ => mem_univ _) (by rw [h0, zero_smul])
      have hnorm : ‖t • x₀‖ ≤ ε / 4 := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2.le).trans hx₀.le
      have hone : g (t • x₀) = x₀ := by
        have : χ (t • x₀) = 1 := χ.one_of_mem_closedBall (by simpa using hnorm)
        simp [g, this]
      rw [hone]
      exact ((hasDerivAt_id t).smul_const x₀ |>.congr_deriv (one_smul ℝ x₀)).hasDerivWithinAt
    have h₁ := h (right_mem_Icc.mpr zero_le_one)
    simpa using h₁

theorem volume_critical_values_sphere {b : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (hF : finrank ℝ F = b) {N : Type*} [TopologicalSpace N] [SecondCountableTopology N]
    [ChartedSpace (EuclideanSpace ℝ (Fin b)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) ∞ N] {O : Set N} (hO : IsOpen O) {g : N → F}
    (hg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) 𝓘(ℝ, F) ∞ g O) :
    volume (g '' {y | y ∈ O ∧ ¬Surjective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin b)) 𝓘(ℝ, F) g y)}) = 0 := by
  let E := EuclideanSpace ℝ (Fin b)
  obtain ⟨t, ht, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun y : N => chart_source_mem_nhds E y)
  let e : F ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by rw [hF, finrank_euclideanSpace_fin])
  let c : N → OpenPartialHomeomorph N E := fun y => chartAt E y
  let h : N → E → F := fun y => g ∘ (c y).symm
  let W : N → Set E := fun y => (c y).target ∩ (c y).symm ⁻¹' O
  have hW : ∀ y, IsOpen (W y) := fun y => (c y).isOpen_inter_preimage_symm hO
  have hsmooth : ∀ y w, w ∈ W y → ContDiffAt ℝ ∞ (h y) w := by
    intro y w hw
    rw [← contMDiffAt_iff_contDiffAt]
    have h₁ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (c y).symm w :=
      (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) y)).contMDiffAt
        ((c y).open_target.mem_nhds hw.1)
    exact (hg.contMDiffAt (hO.mem_nhds hw.2)).comp w h₁
  let C : N → Set E := fun y => {w | w ∈ W y ∧ ¬Surjective (fderiv ℝ (h y) w)}
  have hnull : ∀ y, volume (h y '' C y) = 0 := by
    intro y
    have hdet : volume ((e ∘ h y) '' C y) = 0 := by
      refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
        (f' := fun w => (e : F →L[ℝ] E).comp (fderiv ℝ (h y) w)) (fun w hw => ?_) fun w hw => ?_
      · exact (e.hasFDerivAt.comp w
          ((hsmooth y w hw.1).differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt
      · by_contra hdet
        refine hw.2 fun z => ?_
        have hsurj : Surjective (((e : F →L[ℝ] E).comp (fderiv ℝ (h y) w) : E →L[ℝ] E) :
            E →ₗ[ℝ] E) := ((Module.End.isUnit_iff _).mp
          ((LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))).surjective
        obtain ⟨v, hv⟩ := hsurj (e z)
        exact ⟨v, e.injective hv⟩
    have himage : h y '' C y = e.symm '' ((e ∘ h y) '' C y) := by
      rw [image_image]
      exact image_congr fun w _ => (e.symm_apply_apply _).symm
    rw [himage]
    let e' : F ≃L[ℝ] E := e
    have hdiff : DifferentiableOn ℝ (fun w : E => (e'.symm w : F)) ((e ∘ h y) '' C y) :=
      e'.symm.differentiable.differentiableOn
    have hdim : finrank ℝ E = finrank ℝ F := by rw [hF, finrank_euclideanSpace_fin]
    let i : F ≃ₗᵢ[ℝ] E := (stdOrthonormalBasis ℝ F).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hF))
    have h0 : volume ((i ∘ e.symm) '' ((e ∘ h y) '' C y)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (i.toContinuousLinearEquiv.differentiable.comp e.symm.differentiable).differentiableOn hdet
    have hi : (i ∘ e.symm) '' ((e ∘ h y) '' C y) =
        i.symm ⁻¹' (e.symm '' ((e ∘ h y) '' C y)) := by
      rw [image_comp]
      exact i.toEquiv.image_eq_preimage_symm _
    rw [hi] at h0
    rwa [(i.symm.measurePreserving).measure_preimage_emb
      i.symm.toHomeomorph.measurableEmbedding] at h0
  refine measure_mono_null ?_ ((measure_biUnion_null_iff ht).mpr fun y _ => hnull y)
  rintro _ ⟨z, ⟨hzO, hz⟩, rfl⟩
  have hz' : z ∈ ⋃ y ∈ t, (chartAt E y).source := hcover ▸ mem_univ z
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.mp hz'
  refine mem_iUnion₂.mpr ⟨y, hy, c y z, ⟨⟨(c y).map_source hzy, ?_⟩, fun hsurj => hz ?_⟩, ?_⟩
  · change (c y).symm (c y z) ∈ O
    rwa [(c y).left_inv hzy]
  · have hmem : c y z ∈ W y := by
      refine ⟨(c y).map_source hzy, ?_⟩
      change (c y).symm (c y z) ∈ O
      rwa [(c y).left_inv hzy]
    have hc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c y) z :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) y)).contMDiffAt
        ((c y).open_source.mem_nhds hzy)).mdifferentiableAt (by simp)
    have hev : g =ᶠ[𝓝 z] h y ∘ c y := by
      filter_upwards [(c y).open_source.mem_nhds hzy] with u hu
      change g u = g ((c y).symm (c y u))
      rw [(c y).left_inv hu]
    have hh : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) (h y) (c y z) :=
      ((hsmooth y _ hmem).differentiableAt (by simp)).mdifferentiableAt
    have hcomp := (hh.hasMFDerivAt.comp z hc.hasMFDerivAt).congr_of_eventuallyEq hev
    have hcinj : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c y) z) := by
      have hloc : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c y).symm (c y z) :=
        ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) y)).contMDiffAt
          ((c y).open_target.mem_nhds ((c y).map_source hzy))).mdifferentiableAt (by simp)
      have h₁ : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c y) ((c y).symm (c y z)) := by
        rwa [(c y).left_inv hzy]
      have h₂ := h₁.hasMFDerivAt.comp (c y z) hloc.hasMFDerivAt
      have h₃ : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (c y ∘ (c y).symm) (c y z)
          (ContinuousLinearMap.id ℝ E) :=
        (hasMFDerivAt_id (c y z)).congr_of_eventuallyEq
          ((c y).eventually_right_inverse ((c y).map_source hzy))
      have h₄ := hasMFDerivAt_unique h₂ h₃
      have h₅ : (c y).symm (c y z) = z := (c y).left_inv hzy
      intro v
      rw [h₅] at h₄
      exact ⟨_, DFunLike.congr_fun h₄ v⟩
    rw [hcomp.mfderiv]
    have hsurj' : Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) (h y) (c y z)) := by
      rw [mfderiv_eq_fderiv]
      exact hsurj
    exact hsurj'.comp hcinj
  · change g ((c y).symm (c y z)) = g z
    rw [(c y).left_inv hzy]

theorem exists_isotopy_transverse {n a m α β : ℕ} {M : CompactManifold.{u} (manifoldModel n)}
    (T : Fin α → SurgeryTube M (a + 1) m)
    (hT : Pairwise (Disjoint on fun i => range fun s => (T i).toFun (s, 0)))
    (j : Fin β → HandleSphere (m + 2) → M)
    (hj : ∀ y, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (manifoldModel n) ∞ (j y))
    (Z : Set M) (hZ : IsClosed Z) (hTZ : ∀ i s, (T i).toFun (s, 0) ∉ Z) :
    ∃ (F : Isotopy M M) (Φ : M ≃ₘ⟮manifoldModel n, manifoldModel n⟯ M),
      F.IsSmooth (DiffStructure.ofChartedSpace (manifoldModel n) M)
        (DiffStructure.ofChartedSpace (manifoldModel n) M) ∧
      F.slice 0 = Homeomorph.refl M ∧ F.support ⊆ (manifoldModel n).interior M ∧
      F.slice 1 = Φ.toHomeomorph ∧ (∀ z ∈ Z, Φ z = z) ∧
      ∀ i y, Whitney.IsTransverse (EuclideanSpace ℝ (Fin a)) (EuclideanSpace ℝ (Fin (m + 1)))
        (manifoldModel n) (Φ ∘ fun s => (T i).toFun (s, 0)) (j y) := by
  classical
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let S := HandleSphere (a + 1)
  let EA := EuclideanSpace ℝ (Fin a)
  let ST := (modelWithCornersSelf ℝ EA).prod (modelWithCornersSelf ℝ E)
  have hTsm : ∀ i, ContMDiff ST (manifoldModel n) ∞ (T i).toFun := fun i =>
    (T i).isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
  have hTo : ∀ i, IsOpenEmbedding (T i).toFun := fun i =>
    (T i).isSmoothOpenEmbedding.isOpenEmbedding
  have hScompact : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hcore : ∀ i, IsCompact (range fun s => (T i).toFun (s, 0)) := fun i =>
    isCompact_range ((hTo i).continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨U, hU, hUd⟩ : ∃ U : Fin α → Set M,
      (∀ i, IsOpen (U i) ∧ (range fun s => (T i).toFun (s, 0)) ⊆ U i) ∧
        Pairwise (Disjoint on U) := by
    suffices ∃ U : Fin α → Set M,
        (∀ i, IsOpen (U i) ∧ (range fun s => (T i).toFun (s, 0)) ⊆ U i) ∧
          Pairwise (Disjoint on U) from this
    have hsep : ∀ i i' : Fin α, i ≠ i' → ∃ u v : Set M, IsOpen u ∧ IsOpen v ∧
        (range fun s => (T i).toFun (s, 0)) ⊆ u ∧ (range fun s => (T i').toFun (s, 0)) ⊆ v ∧
        Disjoint u v := fun i i' h => SeparatedNhds.of_isCompact_isCompact (hcore i) (hcore i') (hT h)
    choose! u v hu hv hsu hsv huv using hsep
    refine ⟨fun i => ⋂ i' ∈ Finset.univ.erase i, u i i' ∩ v i' i, fun i => ⟨?_, ?_⟩,
      fun i i' h => ?_⟩
    · refine isOpen_biInter_finset fun i' hi' => ?_
      have h := Finset.ne_of_mem_erase hi'
      exact (hu i i' h.symm).inter (hv i' i h)
    · refine subset_iInter₂ fun i' hi' => ?_
      have h := Finset.ne_of_mem_erase hi'
      exact subset_inter (hsu i i' h.symm) (hsv i' i h)
    · refine (huv i i' h).mono ?_ ?_
      · exact (biInter_subset_of_mem (Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩)).trans
          inter_subset_left
      · exact (biInter_subset_of_mem (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)).trans
          inter_subset_right
  have htube : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s : S, ∀ v : E, ‖v‖ < ε →
      (T i).toFun (s, v) ∈ U i ∩ Zᶜ := by
    intro i
    have h₁ : ∀ᶠ v in 𝓝 (0 : E), ∀ s ∈ (univ : Set S), (T i).toFun (s, v) ∈ U i ∩ Zᶜ := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
      have h₂ : (fun p : E × S => (T i).toFun (p.2, p.1)) ⁻¹' (U i ∩ Zᶜ) ∈ 𝓝 ((0 : E), s) :=
        ((hTo i).continuous.comp continuous_swap).continuousAt.preimage_mem_nhds
          (((hU i).1.inter hZ.isOpen_compl).mem_nhds ⟨(hU i).2 ⟨s, rfl⟩, hTZ i s⟩)
      exact h₂
    obtain ⟨δ, hδ, hsub⟩ := Metric.eventually_nhds_iff.mp h₁
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε s v hv
    exact hsub (by simpa using hv.trans hε.2) s (mem_univ _)
  obtain ⟨ε, hεZ, hεpos⟩ : ∃ ε : ℝ, (∀ i, ∀ s : S, ∀ v : E, ‖v‖ < ε →
      (T i).toFun (s, v) ∈ U i ∩ Zᶜ) ∧ 0 < ε :=
    ((eventually_all.mpr htube).and self_mem_nhdsWithin).exists
  have hε : ∀ i, ∀ s : S, ∀ v : E, ‖v‖ < ε → (T i).toFun (s, v) ∈ U i :=
    fun i s v hv => (hεZ i s v hv).1
  have hSne : Nonempty S :=
    ⟨⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩⟩
  have hinvT : ∀ i, ∃ Θ : M → S × E, ContMDiffOn (manifoldModel n) ST ∞ Θ
      (range (T i).toFun) ∧ ∀ w, Θ ((T i).toFun w) = w := by
    intro i
    refine ⟨invFun (T i).toFun, fun y hy => ?_, leftInverse_invFun (hTo i).injective⟩
    obtain ⟨w, rfl⟩ := hy
    have hloc := (T i).isSmoothOpenEmbedding.isLocalDiffeomorph w
    have h₁ : ContMDiffAt (manifoldModel n) ST ∞ hloc.localInverse ((T i).toFun w) :=
      hloc.contMDiffOn_localInverse.contMDiffAt
        (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)
    refine (h₁.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hloc.localInverse_eventuallyEq_right,
      hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source] with u hu _
    change (T i).toFun (hloc.localInverse u) = u at hu
    conv_lhs => rw [← hu]
    exact leftInverse_invFun (hTo i).injective _
  choose Θ hΘ hΘT using hinvT
  have hOj : ∀ i y, IsOpen (j y ⁻¹' range (T i).toFun) := fun i y =>
    (hTo i).isOpen_range.preimage (hj y).continuous
  let g : Fin α → Fin β → HandleSphere (m + 2) → E := fun i y z => (Θ i (j y z)).2
  have hg : ∀ i y, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, E) ∞ (g i y)
      (j y ⁻¹' range (T i).toFun) := fun i y =>
    contMDiff_snd.comp_contMDiffOn ((hΘ i).comp (hj y).contMDiffOn fun _ h => h)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = (m + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hx : ∀ i, ∃ x : E, ‖x‖ < ε / 4 ∧ ∀ y z, z ∈ j y ⁻¹' range (T i).toFun → g i y z = x →
      Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, E) (g i y) z) := by
    intro i
    have hnull : volume (⋃ y, g i y '' {z | z ∈ j y ⁻¹' range (T i).toFun ∧ ¬Surjective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, E) (g i y) z)}) = 0 :=
      measure_iUnion_null fun y => volume_critical_values_sphere (b := m + 1) (F := E)
        finrank_euclideanSpace_fin (N := HandleSphere (m + 2)) (hOj i y) (hg i y)
    obtain ⟨x, hxball, hxbad⟩ : ∃ x ∈ ball (0 : E) (ε / 4), x ∉ ⋃ y, g i y ''
        {z | z ∈ j y ⁻¹' range (T i).toFun ∧ ¬Surjective
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, E) (g i y) z)} := by
      by_contra h
      push Not at h
      exact (measure_ball_pos volume (0 : E) (by positivity : 0 < ε / 4)).ne'
        (measure_mono_null h hnull)
    refine ⟨x, mem_ball_zero_iff.mp hxball, fun y z hz hzx => ?_⟩
    by_contra h
    exact hxbad (mem_iUnion.mpr ⟨y, z, ⟨hz, h⟩, hzx⟩)
  choose x hxnorm hxreg using hx
  choose φ hφ hφ0 hφadd hφfix hφ1 using fun i => exists_push_flow hεpos (x i) (hxnorm i)
  let W : Fin α → Set M := fun i => (T i).toFun '' {p | ‖p.2‖ < ε}
  let K : Fin α → Set M := fun i => (T i).toFun '' {p | ‖p.2‖ ≤ ε / 2}
  have hWo : ∀ i, IsOpen (W i) := fun i =>
    (hTo i).isOpenMap _ (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hKc : ∀ i, IsCompact (K i) := by
    intro i
    have h : {p : S × E | ‖p.2‖ ≤ ε / 2} = univ ×ˢ closedBall 0 (ε / 2) := by
      ext p
      simp
    refine IsCompact.image ?_ (hTo i).continuous
    rw [h]
    exact isCompact_univ.prod (isCompact_closedBall _ _)
  have hKW : ∀ i, K i ⊆ W i := fun i =>
    image_mono fun p (hp : ‖p.2‖ ≤ ε / 2) => show ‖p.2‖ < ε by linarith
  have hWd : Pairwise (Disjoint on W) := by
    intro i i' h
    refine (hUd h).mono ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact hε i p.1 p.2 hp
    · rintro _ ⟨p, hp, rfl⟩
      exact hε i' p.1 p.2 hp
  have hstay : ∀ i v t, ‖v‖ < ε → ‖φ i v t‖ < ε := by
    intro i v t hv
    by_contra h
    push Not at h
    have h₁ := hφfix i (φ i v t) (-t) (by linarith)
    rw [hφadd, add_neg_cancel, hφ0] at h₁
    rw [← h₁] at h
    exact absurd hv (not_lt.mpr h)
  obtain ⟨H, hHdef⟩ : ∃ H : ℝ → M → M, ∀ t z, H t z = if h : ∃ i, z ∈ W i then
      (T h.choose).toFun ((Θ h.choose z).1, φ h.choose (Θ h.choose z).2 t) else z :=
    ⟨_, fun _ _ => rfl⟩
  have hHW : ∀ i t (p : S × E), ‖p.2‖ < ε →
      H t ((T i).toFun p) = (T i).toFun (p.1, φ i p.2 t) := by
    intro i t p hp
    have h : ∃ i', (T i).toFun p ∈ W i' := ⟨i, p, hp, rfl⟩
    have hi : h.choose = i := by
      by_contra hne
      exact (hWd hne).ne_of_mem h.choose_spec ⟨p, hp, rfl⟩ rfl
    rw [hHdef, dite_eq_left h, hi, hΘT]
  have hHout : ∀ t z, (∀ i, z ∉ K i) → H t z = z := by
    intro t z hz
    by_cases h : ∃ i, z ∈ W i
    · obtain ⟨i, p, hp, rfl⟩ := h
      have hp2 : ε / 2 ≤ ‖p.2‖ := by
        by_contra h'
        exact hz i ⟨p, (not_le.mp h').le, rfl⟩
      rw [hHW i t p hp, hφfix i p.2 t hp2]
    · rw [hHdef, dite_eq_right h]
  have hH0 : ∀ z, H 0 z = z := by
    intro z
    by_cases h : ∃ i, z ∈ W i
    · obtain ⟨i, p, hp, rfl⟩ := h
      rw [hHW i 0 p hp, hφ0]
    · rw [hHdef, dite_eq_right h]
  have hHinv : ∀ t z, H (-t) (H t z) = z := by
    intro t z
    by_cases h : ∃ i, z ∈ W i
    · obtain ⟨i, p, hp, hpz⟩ := h
      have h₁ : H t z = (T i).toFun (p.1, φ i p.2 t) :=
        (congrArg (H t) hpz.symm).trans (hHW i t p hp)
      have h₂ : (p.1, φ i (φ i p.2 t) (-t)) = p :=
        Prod.ext rfl (by
          change φ i (φ i p.2 t) (-t) = p.2
          rw [hφadd, add_neg_cancel, hφ0])
      exact (congrArg (H (-t)) h₁).trans ((hHW i (-t) (p.1, φ i p.2 t) (hstay i p.2 t hp)).trans
        ((congrArg (T i).toFun h₂).trans hpz))
    · have h₁ : ∀ s, H s z = z := fun s => (hHdef s z).trans (dite_eq_right h)
      exact (congrArg (H (-t)) (h₁ t)).trans (h₁ (-t))
  have hHsm : ContMDiff (𝓘(ℝ, ℝ).prod (manifoldModel n)) (manifoldModel n) ∞ (uncurry H) := by
    rintro ⟨t, z⟩
    by_cases h : ∃ i, z ∈ W i
    · obtain ⟨i, hz⟩ := h
      have hWr : W i ⊆ range (T i).toFun := image_subset_range _ _
      have hΘat : ContMDiffAt (manifoldModel n) ST ∞ (Θ i) z :=
        (hΘ i).contMDiffAt ((hTo i).isOpen_range.mem_nhds (hWr hz))
      have hΘ' : ContMDiffAt (𝓘(ℝ, ℝ).prod (manifoldModel n)) ST ∞
          (fun q : ℝ × M => Θ i q.2) (t, z) := hΘat.comp (t, z) contMDiffAt_snd
      have hφsm : ContMDiff (modelWithCornersSelf ℝ (E × ℝ)) 𝓘(ℝ, E) ∞ (uncurry (φ i)) :=
        (hφ i).contMDiff
      have hpair : ContMDiffAt (𝓘(ℝ, ℝ).prod (manifoldModel n)) 𝓘(ℝ, E × ℝ) ∞
          (fun q : ℝ × M => ((Θ i q.2).2, q.1)) (t, z) :=
        (contMDiffAt_snd.comp _ hΘ').prodMk_space contMDiffAt_fst
      have hflow : ContMDiffAt (𝓘(ℝ, ℝ).prod (manifoldModel n)) ST ∞
          (fun q : ℝ × M => ((Θ i q.2).1, φ i (Θ i q.2).2 q.1)) (t, z) :=
        (contMDiffAt_fst.comp _ hΘ').prodMk (hφsm.contMDiffAt.comp (t, z) hpair)
      have hfull := (hTsm i).contMDiffAt.comp (t, z) hflow
      refine hfull.congr_of_eventuallyEq ?_
      have hmem : ∀ᶠ q : ℝ × M in 𝓝 (t, z), q.2 ∈ W i :=
        continuous_snd.continuousAt.preimage_mem_nhds ((hWo i).mem_nhds hz)
      filter_upwards [hmem] with q hq
      obtain ⟨p, hp, hpq⟩ := hq
      change H q.1 q.2 = (T i).toFun ((Θ i q.2).1, φ i (Θ i q.2).2 q.1)
      rw [← hpq, hHW i q.1 p hp, hΘT]
    · have hzK : z ∈ (⋃ i, K i)ᶜ := by
        rw [mem_compl_iff, mem_iUnion]
        rintro ⟨i, hi⟩
        exact h ⟨i, hKW i hi⟩
      refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      have hmem : ∀ᶠ q : ℝ × M in 𝓝 (t, z), q.2 ∈ (⋃ i, K i)ᶜ :=
        continuous_snd.continuousAt.preimage_mem_nhds
          ((isClosed_iUnion_of_finite fun i => (hKc i).isClosed).isOpen_compl.mem_nhds hzK)
      filter_upwards [hmem] with q hq
      exact hHout q.1 q.2 fun i hi => hq (mem_iUnion.mpr ⟨i, hi⟩)
  have hHneg : ContMDiff (𝓘(ℝ, ℝ).prod (manifoldModel n)) (manifoldModel n) ∞
      (uncurry fun t z => H (-t) z) :=
    hHsm.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hKall : IsCompact (⋃ i, K i) := isCompact_iUnion hKc
  obtain ⟨F, hF, hF0, -, hFsupp, -, hF1⟩ := Isotopy.exists_of_inverse (I := manifoldModel n)
    (V := M) (Φ := H) (Ψ := fun t z => H (-t) z) hHsm hHneg (fun t z => hHinv t z)
    (fun t z => by simpa using hHinv (-t) z) hH0 hKall
    (fun t z hz => hHout t z fun i hi => hz (mem_iUnion.mpr ⟨i, hi⟩))
  have hslice : ∀ t, ContMDiff (manifoldModel n) (manifoldModel n) ∞ (H t) := fun t =>
    hHsm.comp (contMDiff_const.prodMk contMDiff_id)
  let Φ : M ≃ₘ⟮manifoldModel n, manifoldModel n⟯ M :=
    { toFun := H 1
      invFun := H (-1)
      left_inv := hHinv 1
      right_inv := fun z => by simpa using hHinv (-1) z
      contMDiff_toFun := hslice 1
      contMDiff_invFun := hslice (-1) }
  refine ⟨F, Φ, hF, hF0, ?_, Homeomorph.ext hF1, fun z hz => ?_, fun i y s z hsz => ?_⟩
  rotate_left 1
  · refine hHout 1 z fun i ⟨p, hp, hpz⟩ => ?_
    exact (hpz ▸ (hεZ i p.1 p.2 (lt_of_le_of_lt hp (by linarith))).2) hz
  rotate_left 1
  · refine hFsupp.trans (iUnion_subset fun i => ?_)
    rintro _ ⟨p, -, rfl⟩
    exact (((T i).isSmoothOpenEmbedding.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).mp
      BoundarylessManifold.isInteriorPoint
  · have hcoreval : ∀ s : S, Φ ((T i).toFun (s, 0)) = (T i).toFun (s, x i) := by
      intro s
      change H 1 ((T i).toFun (s, 0)) = _
      rw [hHW i 1 (s, 0) (by simpa using hεpos), hφ1]
    have hzT : j y z = (T i).toFun (s, x i) := hsz.symm.trans (hcoreval s)
    have hzO : z ∈ j y ⁻¹' range (T i).toFun := ⟨(s, x i), hzT.symm⟩
    have hgz : g i y z = x i := by
      change (Θ i (j y z)).2 = x i
      rw [hzT, hΘT]
    have hsurj := hxreg i y z hzO hgz
    have hΘj : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ST ∞ (Θ i ∘ j y) z :=
      ((hΘ i).contMDiffAt ((hTo i).isOpen_range.mem_nhds hzO)).comp z (hj y).contMDiffAt
    have hinc : ContMDiff 𝓘(ℝ, EA) ST ∞ (fun s : S => (s, x i)) :=
      contMDiff_id.prodMk contMDiff_const
    have h₁ : (Φ ∘ fun s => (T i).toFun (s, 0)) = (T i).toFun ∘ fun s : S => (s, x i) :=
      funext hcoreval
    have h₂ : j y =ᶠ[𝓝 z] (T i).toFun ∘ (Θ i ∘ j y) := by
      filter_upwards [(hOj i y).mem_nhds hzO] with w hw
      obtain ⟨p, hp⟩ := hw
      change j y w = (T i).toFun (Θ i (j y w))
      rw [← hp, hΘT]
    have hpt : (Θ i ∘ j y) z = (s, x i) := by
      change Θ i (j y z) = _
      rw [hzT, hΘT]
    have hTd : ∀ w, MDifferentiableAt ST (manifoldModel n) (T i).toFun w := fun w =>
      (hTsm i).mdifferentiableAt (by simp)
    have hd₁ := (hTd (s, x i)).hasMFDerivAt.comp s (hinc.mdifferentiableAt (x := s)
      (by simp)).hasMFDerivAt
    have hd₂ := ((hTd ((Θ i ∘ j y) z)).hasMFDerivAt.comp z
      (hΘj.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq h₂
    have hinc' : ∀ u : EA, mfderiv 𝓘(ℝ, EA) ST (fun s : S => (s, x i)) s u = (u, (0 : E)) := by
      intro u
      have h := mfderiv_prodMk (I := 𝓘(ℝ, EA)) (I' := 𝓘(ℝ, EA)) (I'' := 𝓘(ℝ, E))
        (f := fun s : S => s) (g := fun _ : S => x i) (x := s) mdifferentiableAt_id
        mdifferentiableAt_const
      rw [h, mfderiv_const]
      change (mfderiv 𝓘(ℝ, EA) 𝓘(ℝ, EA) (id : S → S) s u, (0 : E)) = (u, (0 : E))
      rw [mfderiv_id]
      rfl
    have hsnd : ∀ v : E, (show EA × E from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ST
        (Θ i ∘ j y) z v).2 = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, E) (g i y) z v := by
      intro v
      have h := (hasMFDerivAt_snd (I := 𝓘(ℝ, EA)) (I' := 𝓘(ℝ, E)) ((Θ i ∘ j y) z)).comp z
        (hΘj.mdifferentiableAt (by simp)).hasMFDerivAt
      have h' : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, E) (g i y) z _ := h
      rw [h'.mfderiv]
      rfl
    have hTsurj : Surjective (mfderiv ST (manifoldModel n) (T i).toFun (s, x i)) :=
      (((T i).isSmoothOpenEmbedding.isLocalDiffeomorph (s, x i)).mfderivToContinuousLinearEquiv
        (by simp)).surjective
    intro w
    obtain ⟨⟨u₁, u₂⟩, hu⟩ := hTsurj w
    obtain ⟨η, hη⟩ := hsurj u₂
    let q : EA × E := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ST (Θ i ∘ j y) z η
    refine ⟨(u₁ - q.1, η), ?_⟩
    have e₁ : ∀ u : EA, mfderiv 𝓘(ℝ, EA) (manifoldModel n) (Φ ∘ fun s => (T i).toFun (s, 0)) s u =
        mfderiv ST (manifoldModel n) (T i).toFun (s, x i) (u, (0 : E)) := by
      intro u
      rw [h₁, hd₁.mfderiv]
      exact congrArg _ (hinc' u)
    have e₂ : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (manifoldModel n) (j y) z η =
        mfderiv ST (manifoldModel n) (T i).toFun (s, x i) q := by
      rw [hd₂.mfderiv]
      change mfderiv ST (manifoldModel n) (T i).toFun ((Θ i ∘ j y) z) q = _
      rw [hpt]
    change (show Fin n → ℝ from mfderiv 𝓘(ℝ, EA) (manifoldModel n)
        (Φ ∘ fun s => (T i).toFun (s, 0)) s (u₁ - q.1)) +
      (show Fin n → ℝ from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (manifoldModel n)
        (j y) z η) = w
    rw [e₁, e₂]
    refine ((mfderiv ST (manifoldModel n) (T i).toFun (s, x i)).map_add _ _).symm.trans ?_
    refine (congrArg _ ?_).trans hu
    refine Prod.ext (sub_add_cancel u₁ q.1) ?_
    change (0 : E) + q.2 = u₂
    rw [zero_add]
    exact (hsnd η).trans hη

end Novikov.SmoothCobordism.Slide
