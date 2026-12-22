module

public import Novikov.TopologicalBordism.BoundaryClass
public import Novikov.SmoothPontryagin
public import Novikov.CupNaturality
public import Novikov.HirzebruchClass
public import Novikov.WallSurgery.Normal.Glue

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Topology Filter OAI.Topology.SingularHomology
open scoped Manifold ContDiff Simplicial

namespace Novikov

namespace PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts

variable {d : ℕ} {M P : ClosedOrientedManifold.{0} d} (ι : M.space ⟶ P.space)

theorem isSmoothChart_trans (hι : IsOpenEmbedding ι) (hM : IsSmoothAtlas M) (hP : IsSmoothAtlas P)
    (hd : IsLocalDiffeomorph 𝓘(ℝ, Fiber d) 𝓘(ℝ, Fiber d) ∞ ι) [Nonempty M.space]
    (e : OpenPartialHomeomorph P.space (Fiber d)) (he : IsSmoothChart P e) :
    IsSmoothChart M ((hι.toOpenPartialHomeomorph ι).trans e) := by
  have : IsManifold 𝓘(ℝ, Fiber d) ∞ M.space := hM
  have : IsManifold 𝓘(ℝ, Fiber d) ∞ P.space := hP
  let φ := hι.toOpenPartialHomeomorph ι
  have hφ : ContMDiff 𝓘(ℝ, Fiber d) 𝓘(ℝ, Fiber d) ∞ φ := hd.contMDiff
  have hφs : ContMDiffOn 𝓘(ℝ, Fiber d) 𝓘(ℝ, Fiber d) ∞ φ.symm φ.target := by
    intro y hy
    obtain ⟨x, rfl⟩ : y ∈ range ι := by
      simpa [φ] using hy
    refine ((hd x).contMDiffAt_localInverse.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(hd x).localInverse_eventuallyEq_right] with z hz
    have h : φ.symm (ι ((hd x).localInverse z)) = (hd x).localInverse z :=
      hι.toOpenPartialHomeomorph_left_inv ι
    exact (congrArg φ.symm hz.symm).trans h
  have h₁ : ContMDiffOn 𝓘(ℝ, Fiber d) 𝓘(ℝ, Fiber d) ∞ (φ.trans e) (φ.trans e).source :=
    (contMDiffOn_of_mem_maximalAtlas he).comp hφ.contMDiffOn fun x hx => hx.2
  have h₂ : ContMDiffOn 𝓘(ℝ, Fiber d) 𝓘(ℝ, Fiber d) ∞ (φ.trans e).symm (φ.trans e).target :=
    hφs.comp ((contMDiffOn_symm_of_mem_maximalAtlas he).mono fun y hy => hy.1) fun y hy => hy.2
  change φ.trans e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fiber d) ∞ M.space
  intro c hc
  have hc' : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fiber d) ∞ M.space :=
    IsManifold.subset_maximalAtlas hc
  refine ⟨?_, ?_⟩
  · refine Novikov.WallSurgery.Normal.mem_contDiffGroupoid_of_contMDiffOn _ ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas hc').comp (h₂.mono fun y hy => hy.1) fun y hy => hy.2
    · exact h₁.comp ((contMDiffOn_symm_of_mem_maximalAtlas hc').mono fun y hy => hy.1)
        fun y hy => hy.2
  · refine Novikov.WallSurgery.Normal.mem_contDiffGroupoid_of_contMDiffOn _ ?_ ?_
    · exact h₁.comp ((contMDiffOn_symm_of_mem_maximalAtlas hc').mono fun y hy => hy.1)
        fun y hy => hy.2
    · exact (contMDiffOn_of_mem_maximalAtlas hc').comp (h₂.mono fun y hy => hy.1) fun y hy => hy.2

theorem isSmoothTangentPullback_restrict (hι : IsOpenEmbedding ι) (hM : IsSmoothAtlas M)
    (hP : IsSmoothAtlas P) (hd : IsLocalDiffeomorph 𝓘(ℝ, Fiber d) 𝓘(ℝ, Fiber d) ∞ ι)
    (q : ℕ) (c : LinearStableCochain (q + 1)) (a : rationalCohomology P.space (q + 1))
    (h : IsSmoothTangentPullback P q c a) :
    IsSmoothTangentPullback M q c (rationalCohomologyMap ι (q + 1) a) := by
  obtain ⟨b, hb, C, hC, correction, hcor⟩ := h
  have hz (x : M.space) : ∃ z, ι x ∈ C.U z := mem_iUnion.1 (C.covers (mem_univ (ι x)))
  choose z hz using hz
  let D : TangentChartCover M :=
    { U := fun x => ι ⁻¹' C.U (z x)
      open_U := fun x => (C.open_U (z x)).preimage ι.hom.continuous
      covers := fun x _ => mem_iUnion.2 ⟨x, hz x⟩
      charts := fun x =>
        have : Nonempty M.space := ⟨x⟩
        (hι.toOpenPartialHomeomorph ι).trans (C.charts (ι x))
      chart_contains := fun x y hxy w hw => by
        have : Nonempty M.space := ⟨x⟩
        exact ⟨mem_univ _, C.chart_contains (ι x) (z y) hxy hw⟩ }
  have hsmall (n : SimplexCategoryᵒᵖ) (s : (TopCat.toSSet.obj M.space).obj n)
      (hs : s ∈ D.small.obj n) : (TopCat.toSSet.map ι).app n s ∈ C.small.obj n := by
    obtain ⟨i, hi⟩ := hs
    refine ⟨z i, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hi ⟨t, rfl⟩
  refine ⟨rationalCocyclePullback ι (q + 1) b, ?_, D, fun x => ?_,
    fun s => correction ⟨(TopCat.toSSet.map ι).app _ s.val, hsmall _ _ s.property⟩,
    fun s g hg ht => ?_⟩
  · rw [rationalCohomologyClass_pullback, hb]
  · have : Nonempty M.space := ⟨x⟩
    exact isSmoothChart_trans ι hι hM hP hd _ (hC (ι x))
  · let s' : C.small.obj (op ⦋q + 1⦌) :=
      ⟨(TopCat.toSSet.map ι).app _ s.val, hsmall _ _ s.property⟩
    have ht' : IsTangentDerivative (C.chartSimplex s') g := by
      intro i j x v
      let y : M.space := (M.space.toSSetObjEquiv (op ⦋q + 1⦌) s.val) x
      let vi : M.space := (M.space.toSSetObjEquiv (op ⦋q + 1⦌) s.val) (Convexity.StdSimplex.single i)
      let vj : M.space := (M.space.toSSetObjEquiv (op ⦋q + 1⦌) s.val) (Convexity.StdSimplex.single j)
      have : Nonempty M.space := ⟨y⟩
      let φ := hι.toOpenPartialHomeomorph ι
      have hy : ι y ∈ (C.charts (ι vi)).source :=
        ((D.chartSimplex s).image_mem i x).2
      refine (ht i j x v).trans (congrArg (fun L : Fiber d →L[ℝ] Fiber d => L v) ?_)
      change fderiv ℝ (fun w => C.charts (ι vj) (φ (φ.symm ((C.charts (ι vi)).symm w))))
          (C.charts (ι vi) (ι y)) =
        fderiv ℝ (fun w => C.charts (ι vj) ((C.charts (ι vi)).symm w)) (C.charts (ι vi) (ι y))
      refine Filter.EventuallyEq.fderiv_eq ?_
      have hcont : ContinuousAt (C.charts (ι vi)).symm (C.charts (ι vi) (ι y)) :=
        (C.charts (ι vi)).continuousAt_symm ((C.charts (ι vi)).map_source hy)
      have hmem : (C.charts (ι vi)).symm (C.charts (ι vi) (ι y)) ∈ range ι := by
        rw [(C.charts (ι vi)).left_inv hy]
        exact mem_range_self _
      filter_upwards [hcont.preimage_mem_nhds (hι.isOpen_range.mem_nhds hmem)] with w hw
      exact congrArg (C.charts (ι vj)) (hι.toOpenPartialHomeomorph_right_inv ι hw)
    have h := hcor s' g hg ht'
    have hv : simplicialCochainValues (TopCat.toSSet.obj M.space) (q + 1)
          (rationalCocyclePullback ι (q + 1) b).1 s.val =
        simplicialCochainValues (TopCat.toSSet.obj P.space) (q + 1) b.1 s'.val :=
      congrFun (simplicialCochainValues_pullback ι (q + 1) b.1) s.val
    rw [hv]
    refine h.trans (Finset.sum_congr rfl fun j _ => ?_)
    have e : (C.small : SSet.{0}).δ j s' =
        ⟨(TopCat.toSSet.map ι).app _ ((D.small : SSet.{0}).δ j s).val,
          hsmall _ _ ((D.small : SSet.{0}).δ j s).property⟩ :=
      Subtype.ext rfl
    rw [e]

theorem isSmoothHirzebruchLClass_restrict (hι : IsOpenEmbedding ι) (hM : IsSmoothAtlas M)
    (hP : IsSmoothAtlas P) (hd : IsLocalDiffeomorph 𝓘(ℝ, Fiber d) 𝓘(ℝ, Fiber d) ∞ ι)
    (i : ℕ) (a : rationalCohomology P.space (4 * i)) (h : IsSmoothHirzebruchLClass P i a) :
    IsSmoothHirzebruchLClass M i (rationalCohomologyMap ι (4 * i) a) := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨fun j => rationalCohomologyMap ι _ (p j), fun j => ?_,
    hirzebruchClassFromPontryagin_pullback ι i i p⟩
  obtain ⟨c, hc, hn, ht⟩ := hp j
  exact ⟨c, hc, hn, isSmoothTangentPullback_restrict ι hι hM hP hd _ c (p j) ht⟩

end PontryaginDef

namespace TopologicalFilling

attribute [local instance] ClosedOrientedManifold.charts

open PontryaginDef

variable {d : ℕ} {Y : TopCat.{0}} {ι : Type} [Fintype ι]
  {M : ι → ClosedOrientedManifold.{0} d} {ε : ι → ℤ} {f : ∀ i, (M i).space ⟶ Y}

theorem sum_cup_eq_zero (W : TopologicalFilling M ε f)
    [IsManifold 𝓘(ℝ, Fin (d + 1) → ℝ) ∞ (↥(W.boundaryᶜ))]
    (Q : ClosedOrientedManifold.{0} d) (hQ : IsSmoothAtlas Q)
    (b : Q.space ≅ TopCat.of W.boundary) (hb : IsSmoothCollar W.collar Q b)
    (incl : ∀ i, (M i).space ⟶ Q.space) (hincl : ∀ i, IsOpenEmbedding (incl i))
    (hsmooth : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, Fiber d) 𝓘(ℝ, Fiber d) ∞ (incl i))
    (hM : ∀ i, IsSmoothAtlas (M i))
    (hbincl : ∀ i x, b.hom (incl i x) = W.boundaryIso ⟨i, x⟩)
    (p j : ℕ) (h : p + 4 * j = d) (x : rationalCohomology Y p)
    (L : ∀ i, rationalCohomology (M i).space (4 * j))
    (hL : ∀ i, IsSmoothHirzebruchLClass (M i) j (L i)) :
    ∑ i, (ε i : ℚ) * rationalCupProduct (M i).space p (4 * j) d h
        (rationalCohomologyMap (f i) p x) (L i) (M i).rationalFundamentalClass = 0 := by
  obtain ⟨LQ, hLQ, -⟩ := isSmoothHirzebruchLClass_existsUnique Q hQ j
  obtain ⟨c, hc⟩ := exists_collaredLClass_extension W.collar Q b hQ hb j LQ hLQ
  have hcL (i : ι) : rationalCohomologyMap (W.inclusion i) (4 * j) c = L i := by
    have hr := isSmoothHirzebruchLClass_restrict (incl i) (hincl i) (hM i) hQ (hsmooth i) j LQ hLQ
    have hu := (isSmoothHirzebruchLClass_existsUnique (M i) (hM i) j).unique hr (hL i)
    have hfac : W.inclusion i = incl i ≫ (b.hom ≫ singularSubspaceIncl W.boundary) := by
      ext y
      exact (congrArg Subtype.val (hbincl i y)).symm
    rw [← hu, ← hc, hfac]
    exact LinearMap.ext fun v =>
      congrArg c (LinearMap.congr_fun (rationalHomologyMap_comp _ _ _) v)
  let z := rationalCupProduct W.total p (4 * j) d h (rationalCohomologyMap W.map p x) c
  have e (i : ι) : rationalCupProduct (M i).space p (4 * j) d h
      (rationalCohomologyMap (f i) p x) (L i) (M i).rationalFundamentalClass =
        z (rationalHomologyMap (W.inclusion i) d (M i).rationalFundamentalClass) := by
    have hf : W.inclusion i ≫ W.map = f i := by
      ext y
      exact W.map_boundary i y
    have he : rationalCohomologyMap (W.inclusion i) d z =
        rationalCupProduct (M i).space p (4 * j) d h (rationalCohomologyMap (f i) p x) (L i) := by
      refine (rationalCupProduct_pullback _ _ _ _ _ _ _).trans ?_
      have hcm : rationalCohomologyMap (W.inclusion i) p (rationalCohomologyMap W.map p x) =
          rationalCohomologyMap (f i) p x := by
        rw [← hf]
        exact LinearMap.ext fun v =>
          (congrArg x (LinearMap.congr_fun (rationalHomologyMap_comp _ _ _) v)).symm
      rw [hcm, hcL]
    exact (LinearMap.congr_fun he (M i).rationalFundamentalClass).symm
  simp_rw [e, ← smul_eq_mul, ← map_smul z]
  rw [← map_sum]
  refine (congrArg z ?_).trans (map_zero z)
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_fundamentalClass_eq_zero W)
  rfl

end TopologicalFilling

end Novikov
