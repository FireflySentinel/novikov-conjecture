module

public import Novikov.TopologicalPontryagin
public import Novikov.StableSmoothing.RadialCompression
public import Novikov.SmoothStructure.Product.Calculus
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix Metric
open scoped Manifold ContDiff

namespace Novikov.StableSmoothing

open DiffStructure

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [T2Space M]
  [SigmaCompactSpace M] {d : ℕ}

theorem exists_smooth_radius (σ : DiffStructure I M) {G : Set (M × (Fin d → ℝ))} (hG : IsOpen G)
    (h0 : ∀ p, (p,(0 : Fin d → ℝ)) ∈ G) :
    ∃ r : M → ℝ, (letI := σ.chartedSpace
      ContMDiff I 𝓘(ℝ,ℝ) ∞ r) ∧ ∀ p, 0 < r p ∧ ∀ v, ‖v‖ < r p → (p,v) ∈ G := by
  let _ := σ.chartedSpace
  have := σ.isManifold
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let t (p : M) : Set ℝ := {r | 0 < r ∧ ∀ v : Fin d → ℝ, ‖v‖ < r → (p,v) ∈ G}
  have ht (p : M) : Convex ℝ (t p) := by
    refine Set.OrdConnected.convex ⟨fun a ha b hb c hc => ?_⟩
    exact ⟨lt_of_lt_of_le ha.1 hc.1,fun v hv => hb.2 v (lt_of_lt_of_le hv hc.2)⟩
  have loc (p : M) : ∃ U ∈ 𝓝 p, ∃ g : M → ℝ, ContMDiffOn I 𝓘(ℝ,ℝ) ∞ g U ∧ ∀ q ∈ U, g q ∈ t q := by
    obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp (hG.mem_nhds (h0 p))
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hW
    refine ⟨V,hV,fun _ => δ,contMDiffOn_const,fun q hq => ⟨hδ,fun v hv => ?_⟩⟩
    exact hVW ⟨hq,hball (mem_ball_zero_iff.mpr hv)⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local I (n := ⊤) ht loc
  exact ⟨g,g.contMDiff,hg⟩

def fiberStructure (d : ℕ) : DiffStructure 𝓘(ℝ,Fin d → ℝ) (Fin d → ℝ) := ofChartedSpace _ _

theorem smoothOn_ofChartedSpace {E₁ H₁ E₂ H₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂) {N P : Type*}
    [TopologicalSpace N] [TopologicalSpace P] [ChartedSpace H₁ N] [IsManifold I₁ ∞ N]
    [ChartedSpace H₂ P] [IsManifold I₂ ∞ P] {f : N → P} {s : Set N} (hs : IsOpen s)
    (h : ContMDiffOn I₁ I₂ ∞ f s) :
    (ofChartedSpace I₁ N).SmoothOn (ofChartedSpace I₂ P) f s := by
  refine (smoothOn_iff _ _ f s hs).mpr ⟨h.continuousOn,fun e he e' he' => ?_⟩
  have m1 : e ∈ IsManifold.maximalAtlas I₁ ∞ N := he
  have m2 : e' ∈ IsManifold.maximalAtlas I₂ ∞ P := he'
  have h1 := (contMDiffOn_iff_of_mem_maximalAtlas' m1 m2
    (s := e.source ∩ (s ∩ f ⁻¹' e'.source)) inter_subset_left (fun x hx => hx.2.2)).1
    (h.mono (inter_subset_right.trans inter_subset_left))
  refine h1.mono ?_
  rintro y ⟨⟨hy,hys⟩,⟨z,rfl⟩⟩
  have hy' : z ∈ e.target := by simpa only [mem_preimage,I₁.left_inv] using hy
  have hys' : e.symm z ∈ s ∩ f ⁻¹' e'.source := by
    simpa only [mem_preimage,I₁.left_inv] using hys
  refine ⟨e.symm z,⟨e.map_target hy',hys'⟩,?_⟩
  change I₁ (e (e.symm z)) = I₁ z
  rw [e.right_inv hy']

theorem smoothOn_comp {E₁ H₁ E₂ H₂ E₃ H₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [TopologicalSpace H₃]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {I₂ : ModelWithCorners ℝ E₂ H₂}
    {I₃ : ModelWithCorners ℝ E₃ H₃} {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {σ₁ : DiffStructure I₁ X} {σ₂ : DiffStructure I₂ Y}
    {σ₃ : DiffStructure I₃ Z} {f : X → Y} {g : Y → Z} {s : Set X} {t : Set Y}
    (hg : σ₂.SmoothOn σ₃ g t) (hf : σ₁.SmoothOn σ₂ f s) (hm : MapsTo f s t) :
    σ₁.SmoothOn σ₃ (g ∘ f) s := by
  let _ := σ₁.chartedSpace
  let _ := σ₂.chartedSpace
  let _ := σ₃.chartedSpace
  exact ContMDiffOn.comp (I' := I₂) hg hf hm

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
theorem prod_fiberStructure_eq (σ : DiffStructure I M) :
    σ.prod (fiberStructure d) = (letI := σ.chartedSpace
      haveI := σ.isManifold
      ofChartedSpace (I.prod 𝓘(ℝ,Fin d → ℝ)) (M × (Fin d → ℝ))) := by
  let _ := σ.chartedSpace
  have := σ.isManifold
  have hr : OpenPartialHomeomorph.refl (Fin d → ℝ) ∈ (fiberStructure d).atlas :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,Fin d → ℝ)) (n := ∞) (0 : Fin d → ℝ)
  refine eq_of_cover {c | ∃ e ∈ σ.atlas, c = e.prod (OpenPartialHomeomorph.refl (Fin d → ℝ))}
    ?_ ?_ fun x => ?_
  · rintro _ ⟨e,he,rfl⟩
    exact prod_mem_atlas σ (fiberStructure d) he hr
  · rintro _ ⟨e,he,rfl⟩
    exact IsManifold.mem_maximalAtlas_prod (I := I) (I' := 𝓘(ℝ,Fin d → ℝ)) (n := ∞)
      (IsManifold.subset_maximalAtlas he)
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ,Fin d → ℝ)) (n := ∞) (0 : Fin d → ℝ))
  · obtain ⟨e,he,hx⟩ := σ.cover x.1
    exact ⟨_,⟨e,he,rfl⟩,hx,mem_univ _⟩

theorem exists_globalStructure (σ : DiffStructure I M) (e : FiberGermRepresentative M (Fin d → ℝ))
    (C : Set M) (hC : IsClosed C) (A : M → Fin d → Fin d → ℝ)
    (hA : letI := σ.chartedSpace
      ContMDiffOn I 𝓘(ℝ,Fin d → Fin d → ℝ) ∞ A (interior C))
    (hO : ∀ p ∈ C, Matrix.of (A p) ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (he : ∀ p ∈ C, ∀ᶠ z in 𝓝 (p,(0 : Fin d → ℝ)), e.coordinates z = (z.1,Matrix.of (A z.1) *ᵥ z.2)) :
    ∃ (h : M × (Fin d → ℝ) → M × (Fin d → ℝ)) (hh : IsOpenEmbedding h),
      (∀ z, (h z).1 = z.1) ∧ (∀ p, ∀ᶠ z in 𝓝 (p,(0 : Fin d → ℝ)), h z = e.coordinates.symm z) ∧
      ∀ W : Opens (M × (Fin d → ℝ)), (∀ z ∈ W, z.1 ∈ interior C) →
        ((σ.prod (fiberStructure d)).comap h hh).restrict W =
          (σ.prod (fiberStructure d)).restrict W := by
  let G₀ : Set (M × (Fin d → ℝ)) := {z | z ∈ e.coordinates.target ∧
    (z.1 ∈ C → e.coordinates.symm z = (z.1,(Matrix.of (A z.1))ᵀ *ᵥ z.2))}
  let G := interior G₀
  have hG0 (p : M) : (p,(0 : Fin d → ℝ)) ∈ G := by
    refine mem_interior_iff_mem_nhds.mpr ?_
    have htgt : (p,(0 : Fin d → ℝ)) ∈ e.coordinates.target := by
      have h := e.coordinates.map_source (e.zero_mem p)
      rwa [e.zero_apply] at h
    refine (e.coordinates.open_target.eventually_mem htgt).and ?_
    by_cases hp : p ∈ C
    · have h1 := he p hp
      have h2 : ∀ᶠ z in 𝓝 (p,(0 : Fin d → ℝ)), z ∈ e.coordinates.source :=
        e.coordinates.open_source.eventually_mem (e.zero_mem p)
      have h3 := e.coordinates.eventually_right_inverse htgt
      have h4 : e.coordinates.symm (p,0) = (p,0) := by
        conv_lhs => rw [←e.zero_apply p]
        exact e.coordinates.left_inv (e.zero_mem p)
      have h5 : Tendsto e.coordinates.symm (𝓝 (p,(0 : Fin d → ℝ))) (𝓝 (p,0)) := by
        have h := e.coordinates.continuousAt_symm htgt
        rwa [ContinuousAt,h4] at h
      filter_upwards [h5.eventually h1,h3,e.coordinates.open_target.eventually_mem htgt]
        with z hz hr hzt hzC
      have hproj : (e.coordinates.symm z).1 = z.1 := by
        have h := e.projection_eq _ (e.coordinates.map_target hzt)
        rw [hr] at h
        exact h.symm
      rw [hr,hproj] at hz
      refine Prod.ext hproj ?_
      have h6 : z.2 = Matrix.of (A z.1) *ᵥ (e.coordinates.symm z).2 := congrArg Prod.snd hz
      change (e.coordinates.symm z).2 = (Matrix.of (A z.1))ᵀ *ᵥ z.2
      rw [h6,mulVec_mulVec,(Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp (hO z.1 hzC),one_mulVec]
    · have : ∀ᶠ z in 𝓝 (p,(0 : Fin d → ℝ)), z.1 ∉ C :=
        continuous_fst.continuousAt.eventually (hC.isOpen_compl.mem_nhds (show p ∈ Cᶜ from hp))
      filter_upwards [this] with z hz h
      exact absurd h hz
  obtain ⟨r,hr,hrG⟩ := exists_smooth_radius σ isOpen_interior hG0
  let _ := σ.chartedSpace
  have := σ.isManifold
  have hrs : ContMDiff I 𝓘(ℝ,ℝ) ∞ r := hr
  have hrc : Continuous r := hrs.continuous
  have hr0 (p) : 0 < r p := (hrG p).1
  have hB0 : 0 < profileBound := by
    have h00 : profile 0 = 0 := profile_of_le (by norm_num)
    exact h00 ▸ profile_lt_bound 0
  have hmem (z : M × (Fin d → ℝ)) : (z.1,compress (r z.1) z.2) ∈ G := by
    refine (hrG z.1).2 _ (lt_of_le_of_lt (norm_le_sqrt_squareNorm _) ?_)
    exact (sqrt_squareNorm_compress_lt (hr0 _) _).trans_le
      (mul_le_of_le_one_right (hr0 _).le profileBound_le_one)
  have hsq : Continuous (squareNorm (d := d)) := contDiff_squareNorm.continuous
  have hcomp : Continuous fun z : M × (Fin d → ℝ) => compress (r z.1) z.2 := by
    have h1 : Continuous fun z : M × (Fin d → ℝ) => squareNorm z.2 / r z.1 ^ 2 :=
      (hsq.comp continuous_snd).div ((hrc.comp continuous_fst).pow 2)
        fun z => (pow_pos (hr0 _) 2).ne'
    exact (contDiff_radialFactor.continuous.comp h1).smul continuous_snd
  let V : Set (M × (Fin d → ℝ)) := {z | Real.sqrt (squareNorm z.2) < r z.1 * profileBound}
  have hV : IsOpen V :=
    isOpen_lt (Real.continuous_sqrt.comp (hsq.comp continuous_snd))
      ((hrc.comp continuous_fst).mul continuous_const)
  have hexp : ContinuousOn (fun z : M × (Fin d → ℝ) => expand (r z.1) z.2) V := by
    intro z hz
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun z : M × (Fin d → ℝ) => squareNorm z.2 / r z.1 ^ 2) z :=
      ((hsq.comp continuous_snd).continuousAt).div
        ((hrc.comp continuous_fst).pow 2).continuousAt (pow_pos (hr0 _) 2).ne'
    have h2 : Real.sqrt (squareNorm z.2 / r z.1 ^ 2) < profileBound := by
      rw [sqrt_squareNorm_div (hr0 _),div_lt_iff₀ (hr0 _),mul_comm]
      exact hz
    exact ((contDiffAt_inverseFactor h2).continuousAt.comp
      (f := fun z : M × (Fin d → ℝ) => squareNorm z.2 / r z.1 ^ 2) h1).smul
      continuous_snd.continuousAt
  let Φ : OpenPartialHomeomorph (M × (Fin d → ℝ)) (M × (Fin d → ℝ)) :=
    { toFun := fun z => (z.1,compress (r z.1) z.2)
      invFun := fun z => (z.1,expand (r z.1) z.2)
      source := univ
      target := V
      map_source' := fun z _ => sqrt_squareNorm_compress_lt (hr0 _) _
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun z _ => Prod.ext rfl (expand_compress (hr0 _) _)
      right_inv' := fun z hz => Prod.ext rfl (compress_expand (hr0 _) hz)
      open_source := isOpen_univ
      open_target := hV
      continuousOn_toFun := (continuous_fst.prodMk hcomp).continuousOn
      continuousOn_invFun := continuous_fst.continuousOn.prodMk hexp }
  have hΦ : IsOpenEmbedding Φ := Φ.isOpenEmbedding rfl
  have hGt : G ⊆ e.coordinates.target := fun z hz => (interior_subset hz).1
  let h (z : M × (Fin d → ℝ)) : M × (Fin d → ℝ) :=
    e.coordinates.symm (z.1,compress (r z.1) z.2)
  have hGe : IsOpenEmbedding (G.domRestrict e.coordinates.symm) := by
    let Ψ := e.coordinates.symm.restrOpen G isOpen_interior
    have hs : Ψ.source = G := by
      change e.coordinates.target ∩ G = G
      exact inter_eq_right.mpr hGt
    have h1 := Ψ.isOpenEmbedding_restrict
    let k : G ≃ₜ Ψ.source := Homeomorph.setCongr hs.symm
    exact h1.comp k.isOpenEmbedding
  have hh : IsOpenEmbedding h := by
    have h1 : IsOpenEmbedding (codRestrict Φ G hmem) := by
      refine IsOpenEmbedding.of_comp _ isOpen_interior.isOpenEmbedding_subtypeVal ?_
      exact hΦ
    exact hGe.comp h1
  have hfst (z) : (h z).1 = z.1 := by
    have h1 := e.projection_eq _ (e.coordinates.map_target (hGt (hmem z)))
    rw [e.coordinates.right_inv (hGt (hmem z))] at h1
    exact h1.symm
  refine ⟨h,hh,hfst,fun p => ?_,fun W hW => ?_⟩
  · have h1 : ∀ᶠ z in 𝓝 (p,(0 : Fin d → ℝ)), Real.sqrt (squareNorm z.2) < r z.1 / 2 := by
      have hc : ContinuousAt (fun z : M × (Fin d → ℝ) =>
          r z.1 / 2 - Real.sqrt (squareNorm z.2)) (p,0) :=
        (((hrc.comp continuous_fst).div_const 2).sub
          (Real.continuous_sqrt.comp (hsq.comp continuous_snd))).continuousAt
      have h0 : 0 < r p / 2 - Real.sqrt (squareNorm (0 : Fin d → ℝ)) := by
        have : squareNorm (0 : Fin d → ℝ) = 0 := by simp [squareNorm]
        rw [this,Real.sqrt_zero,sub_zero]
        exact half_pos (hr0 p)
      filter_upwards [hc.eventually (isOpen_Ioi.mem_nhds h0)] with z hz
      exact sub_pos.mp hz
    filter_upwards [h1] with z hz
    change e.coordinates.symm (z.1,compress (r z.1) z.2) = _
    rw [compress_of_small (hr0 _) hz]
  · let τ := σ.prod (fiberStructure d)
    have hWC (z : W) : z.1.1 ∈ C := interior_subset (hW _ z.2)
    have hval (z : W) : h z.1 = (z.1.1,(Matrix.of (A z.1.1))ᵀ *ᵥ compress (r z.1.1) z.1.2) := by
      exact (interior_subset (hmem z.1)).2 (hWC z)
    let f : W → M × (Fin d → ℝ) := fun z => h z.1
    have hf : IsOpenEmbedding f := hh.comp W.isOpen.isOpenEmbedding_subtypeVal
    change (τ.comap h hh).comap Subtype.val W.isOpen.isOpenEmbedding_subtypeVal = τ.restrict W
    rw [comap_comp]
    change τ.comap f hf = τ.restrict W
    let τ₀ : DiffStructure (I.prod 𝓘(ℝ,Fin d → ℝ)) (M × (Fin d → ℝ)) :=
      ofChartedSpace (I.prod 𝓘(ℝ,Fin d → ℝ)) (M × (Fin d → ℝ))
    have hτ0 : τ = τ₀ := prod_fiberStructure_eq σ
    have hAs : ContMDiffOn I 𝓘(ℝ,Fin d → Fin d → ℝ) ∞ A (interior C) := hA
    let U₀ : Set (M × (Fin d → ℝ)) := Prod.fst ⁻¹' interior C
    have hU₀ : IsOpen U₀ := isOpen_interior.preimage continuous_fst
    have hrP : ContMDiff (I.prod 𝓘(ℝ,Fin d → ℝ)) 𝓘(ℝ,ℝ) ∞ fun w : M × (Fin d → ℝ) => r w.1 :=
      hrs.comp contMDiff_fst
    have hAP : ContMDiffOn (I.prod 𝓘(ℝ,Fin d → ℝ)) 𝓘(ℝ,Fin d → Fin d → ℝ) ∞
        (fun w : M × (Fin d → ℝ) => A w.1) U₀ :=
      hAs.comp contMDiff_fst.contMDiffOn fun _ h => h
    have hmv : ContDiff ℝ ∞ fun w : (Fin d → Fin d → ℝ) × (Fin d → ℝ) =>
        (Matrix.of w.1)ᵀ *ᵥ w.2 := by
      refine contDiff_pi.mpr fun i => ?_
      change ContDiff ℝ ∞ fun w : (Fin d → Fin d → ℝ) × (Fin d → ℝ) => ∑ j, w.1 j i * w.2 j
      exact ContDiff.sum fun j _ => ((contDiff_pi.mp (contDiff_pi.mp contDiff_fst j) i)).mul
        (contDiff_pi.mp contDiff_snd j)
    have hmv' : ContDiff ℝ ∞ fun w : (Fin d → Fin d → ℝ) × (Fin d → ℝ) =>
        (Matrix.of w.1) *ᵥ w.2 := by
      refine contDiff_pi.mpr fun i => ?_
      change ContDiff ℝ ∞ fun w : (Fin d → Fin d → ℝ) × (Fin d → ℝ) => ∑ j, w.1 i j * w.2 j
      exact ContDiff.sum fun j _ => ((contDiff_pi.mp (contDiff_pi.mp contDiff_fst i) j)).mul
        (contDiff_pi.mp contDiff_snd j)
    have hcomp' : ContDiffOn ℝ ∞ (fun w : ℝ × (Fin d → ℝ) => compress w.1 w.2) {w | 0 < w.1} :=
      contDiff_compress contDiffOn_fst (fun _ h => h) contDiffOn_snd
    have hcP : ContMDiff (I.prod 𝓘(ℝ,Fin d → ℝ)) 𝓘(ℝ,Fin d → ℝ) ∞
        fun w : M × (Fin d → ℝ) => compress (r w.1) w.2 :=
      hcomp'.contMDiffOn.comp_contMDiff (hrP.prodMk_space contMDiff_snd) fun w => hr0 _
    let F (w : M × (Fin d → ℝ)) : M × (Fin d → ℝ) :=
      (w.1,(Matrix.of (A w.1))ᵀ *ᵥ compress (r w.1) w.2)
    have hF : ContMDiffOn (I.prod 𝓘(ℝ,Fin d → ℝ)) (I.prod 𝓘(ℝ,Fin d → ℝ)) ∞ F U₀ :=
      contMDiff_fst.contMDiffOn.prodMk
        (hmv.contMDiff.comp_contMDiffOn (hAP.prodMk_space hcP.contMDiffOn))
    have hFτ : τ.SmoothOn τ F U₀ := by
      rw [hτ0]
      exact smoothOn_ofChartedSpace _ _ hU₀ hF
    have hfτ : (τ.restrict W).Smooth τ f := by
      have h1 := smoothOn_comp (s := univ) (t := U₀) hFτ
        (τ.smoothOn_comap (M := W) W.isOpen.isOpenEmbedding_subtypeVal) fun z _ => hW _ z.2
      have e : F ∘ (Subtype.val : W → M × (Fin d → ℝ)) = f := funext fun z => (hval z).symm
      have h2 : (τ.restrict W).SmoothOn τ f univ :=
        (congrArg (fun φ => (τ.restrict W).SmoothOn τ φ univ) e).mp h1
      let _ := (τ.restrict W).chartedSpace
      let _ := τ.chartedSpace
      exact contMDiffOn_univ.mp h2
    let Gm (w : M × (Fin d → ℝ)) : M × (Fin d → ℝ) :=
      (w.1,expand (r w.1) (Matrix.of (A w.1) *ᵥ w.2))
    have hGf (z : W) : Gm (f z) = z.1 := by
      have h1 : (Matrix.of (A (f z).1)) *ᵥ (f z).2 = compress (r z.1.1) z.1.2 := by
        change (Matrix.of (A (h z.1).1)) *ᵥ (h z.1).2 = _
        rw [hval z,mulVec_mulVec,(Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (hO _ (hWC z)),
          one_mulVec]
      change ((f z).1,expand (r (f z).1) (Matrix.of (A (f z).1) *ᵥ (f z).2)) = z.1
      rw [h1]
      refine Prod.ext (hfst z.1) ?_
      change expand (r (h z.1).1) (compress (r z.1.1) z.1.2) = z.1.2
      rw [hfst z.1,expand_compress (hr0 _)]
    have hfo : IsOpen (range f) := hf.isOpen_range
    have hGτ : ContMDiffOn (I.prod 𝓘(ℝ,Fin d → ℝ)) (I.prod 𝓘(ℝ,Fin d → ℝ)) ∞ Gm (range f) := by
      intro w hw
      obtain ⟨z,rfl⟩ := hw
      have h1 : (f z).1 ∈ interior C := by
        change (h z.1).1 ∈ _
        rw [hfst]
        exact hW _ z.2
      have hA1 : ContMDiffAt (I.prod 𝓘(ℝ,Fin d → ℝ)) 𝓘(ℝ,Fin d → Fin d → ℝ) ∞
          (fun w : M × (Fin d → ℝ) => A w.1) (f z) :=
        (hAs.contMDiffAt (isOpen_interior.mem_nhds h1)).comp (I' := I) (f z) contMDiff_fst.contMDiffAt
      have hr1 : ContMDiffAt (I.prod 𝓘(ℝ,Fin d → ℝ)) 𝓘(ℝ,ℝ) ∞
          (fun w : M × (Fin d → ℝ) => r w.1) (f z) :=
        (hrs.comp contMDiff_fst).contMDiffAt
      have hu := (hmv'.contDiffAt.comp_contMDiffAt
        (hA1.prodMk_space (contMDiff_snd.contMDiffAt (x := f z))))
      have hb : Real.sqrt (squareNorm (Matrix.of (A (f z).1) *ᵥ (f z).2)) <
          r (f z).1 * profileBound := by
        have h2 : (Matrix.of (A (f z).1)) *ᵥ (f z).2 = compress (r z.1.1) z.1.2 := by
          change (Matrix.of (A (h z.1).1)) *ᵥ (h z.1).2 = _
          rw [hval z,mulVec_mulVec,(Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp (hO _ (hWC z)),
            one_mulVec]
        rw [h2,show r (f z).1 = r z.1.1 from congrArg r (hfst z.1)]
        exact sqrt_squareNorm_compress_lt (hr0 _) _
      let D : Set (ℝ × (Fin d → ℝ)) :=
        {w | 0 < w.1 ∧ Real.sqrt (squareNorm w.2) < w.1 * profileBound}
      have hD : IsOpen D := (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt (Real.continuous_sqrt.comp (hsq.comp continuous_snd))
          (continuous_fst.mul continuous_const))
      have he' : ContDiffOn ℝ ∞ (fun w : ℝ × (Fin d → ℝ) => expand w.1 w.2) D :=
        contDiffOn_expand hD contDiffOn_fst (fun _ h => h.1) contDiffOn_snd fun _ h => h.2
      have h3 := ContDiffAt.comp_contMDiffAt
        (f := fun w : M × (Fin d → ℝ) => (r w.1,Matrix.of (A w.1) *ᵥ w.2)) (x := f z)
        (he'.contDiffAt (hD.mem_nhds (show (r (f z).1,
          Matrix.of (A (f z).1) *ᵥ (f z).2) ∈ D from ⟨hr0 _,hb⟩))) (hr1.prodMk_space hu)
      exact (contMDiff_fst.contMDiffAt.prodMk h3).contMDiffWithinAt
    have hGτ' : τ.SmoothOn τ Gm (range f) := by
      rw [hτ0]
      exact smoothOn_ofChartedSpace _ _ hfo hGτ
    cases isEmpty_or_nonempty W
    · exact Subsingleton.elim _ _
    have hmaps : MapsTo Gm (range f) (range (Subtype.val : W → M × (Fin d → ℝ))) := by
      rintro _ ⟨z,rfl⟩
      rw [hGf]
      exact mem_range_self z
    have hg := smoothOn_comp
      (τ.smoothOn_invFun_comap (M := W) W.isOpen.isOpenEmbedding_subtypeVal) hGτ' hmaps
    refine comap_eq_of_smooth (σ := τ.restrict W) (τ := τ) hf hfτ
      (g := invFun (Subtype.val : W → M × (Fin d → ℝ)) ∘ Gm) (fun z => ?_) hg
    change invFun (Subtype.val : W → M × (Fin d → ℝ)) (Gm (f z)) = z
    rw [hGf]
    exact leftInverse_invFun Subtype.val_injective z

end Novikov.StableSmoothing
