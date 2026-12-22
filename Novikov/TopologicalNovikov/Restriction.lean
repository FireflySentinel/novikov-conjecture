module

public import Novikov.PontryaginTangentComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Filter Set Topology HomologicalComplex
open scoped Simplicial

namespace Novikov.PontryaginDef

def realSnoc (d : ℕ) : Fiber d × ℝ ≃ₜ Fiber (d+1) where
  toFun p := Fin.snoc p.1 p.2
  invFun v := (Fin.init v, v (Fin.last d))
  left_inv := fun ⟨u, t⟩ => by simp
  right_inv v := Fin.snoc_init_self v
  continuous_toFun := Continuous.finSnoc continuous_fst continuous_snd
  continuous_invFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
    (continuous_apply (Fin.last d))

variable {d : ℕ} {N : ClosedOrientedManifold.{0} d} {X : ClosedOrientedManifold.{0} (d+1)}
  (e : C(N.space × ℝ, X.space)) (he : IsOpenEmbedding e)

def zeroSlice (e : C(N.space × ℝ, X.space)) : N.space ⟶ X.space :=
  TopCat.ofHom ⟨fun y => e (y, 0), e.continuous.comp (continuous_id.prodMk continuous_const)⟩

def productChart (φ : OpenPartialHomeomorph N.space (Fiber d)) [Nonempty (N.space × ℝ)] :
    OpenPartialHomeomorph X.space (Fiber (d+1)) :=
  (he.toOpenPartialHomeomorph e).symm.trans
    ((φ.prod (OpenPartialHomeomorph.refl ℝ)).trans (realSnoc d).toOpenPartialHomeomorph)

theorem productChart_source (φ : OpenPartialHomeomorph N.space (Fiber d))
    [Nonempty (N.space × ℝ)] :
    (productChart e he φ).source = e '' (φ.source ×ˢ (univ : Set ℝ)) := by
  have h₁ : ((φ.prod (OpenPartialHomeomorph.refl ℝ)).trans
      (realSnoc d).toOpenPartialHomeomorph).source = φ.source ×ˢ (univ : Set ℝ) := by
    simp
  have h₂ : (productChart e he φ).source =
      range e ∩ (he.toOpenPartialHomeomorph e).symm ⁻¹' (φ.source ×ˢ (univ : Set ℝ)) := by
    unfold productChart
    rw [OpenPartialHomeomorph.trans_source, h₁, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
  have h₃ (p : N.space × ℝ) : (he.toOpenPartialHomeomorph e).symm (e p) = p :=
    he.toOpenPartialHomeomorph_left_inv e
  rw [h₂]
  ext x
  constructor
  · rintro ⟨⟨p, rfl⟩, h⟩
    rw [mem_preimage, h₃] at h
    exact ⟨p, h, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨mem_range_self p, ?_⟩
    rw [mem_preimage, h₃]
    exact hp

theorem productChart_apply (φ : OpenPartialHomeomorph N.space (Fiber d))
    [Nonempty (N.space × ℝ)] (p : N.space × ℝ) :
    productChart e he φ (e p) = realSnoc d (φ p.1, p.2) := by
  have h : (he.toOpenPartialHomeomorph e).symm (e p) = p :=
    he.toOpenPartialHomeomorph_left_inv e
  change realSnoc d (Prod.map φ id ((he.toOpenPartialHomeomorph e).symm (e p))) = _
  rw [h]
  rfl

theorem productChart_symm_apply (φ : OpenPartialHomeomorph N.space (Fiber d))
    [Nonempty (N.space × ℝ)] (u : Fiber d) (t : ℝ) :
    (productChart e he φ).symm (realSnoc d (u, t)) = e (φ.symm u, t) := by
  change e (Prod.map φ.symm id ((realSnoc d).symm (realSnoc d (u, t)))) = _
  rw [(realSnoc d).symm_apply_apply]
  rfl

include he in
theorem exists_compatibleCovers :
    ∃ (CN : TangentChartCover N) (CX : TangentChartCover X),
      (∀ i, ∃ j, zeroSlice e '' CN.U i ⊆ CX.U j) ∧
      ∀ y, ∀ u : Fiber d, ∀ w : ℝ,
        CX.charts (e (y, 0)) (e (y, 0)) = realSnoc d (CN.charts y y, 0) ∧
        (CX.charts (e (y, 0))).symm (realSnoc d (u, w)) = e ((CN.charts y).symm u, w) ∧
        ∀ p : N.space × ℝ, CX.charts (e (y, 0)) (e p) = realSnoc d (CN.charts y p.1, p.2) := by
  classical
  let : T2Space N.space := N.hausdorff
  let : CompactSpace N.space := N.compact
  let : SecondCountableTopology N.space := N.secondCountable
  let : T2Space X.space := X.hausdorff
  let : CompactSpace X.space := X.compact
  let : SecondCountableTopology X.space := X.secondCountable
  let : MetricSpace N.space := TopologicalSpace.metrizableSpaceMetric N.space
  let : MetricSpace X.space := TopologicalSpace.metrizableSpaceMetric X.space
  by_cases hne : IsEmpty N.space
  · refine ⟨tangentChartCover N, tangentChartCover X, fun i => isEmptyElim i, fun y => isEmptyElim y⟩
  rw [not_isEmpty_iff] at hne
  let : ChartedSpace (Fiber d) N.space := N.charts
  let : ChartedSpace (Fiber (d+1)) X.space := X.charts
  let AN : N.space → Set N.space := fun x => (chartAt (Fiber d) x).source
  obtain ⟨δ, hδ, hr⟩ := lebesgue_number_lemma_of_metric (c := AN) isCompact_univ
    (fun x => (chartAt (Fiber d) x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source (Fiber d) x⟩)
  let chosen (y : N.space) := (hr y (mem_univ y)).choose
  have hchosen (y : N.space) : Metric.ball y δ ⊆ AN (chosen y) := (hr y (mem_univ y)).choose_spec
  let φ (y : N.space) := chartAt (Fiber d) (chosen y)
  have hρ : ∃ ρ > 0, ∀ y : N.space, ∀ x : X.space, dist x (e (y, 0)) < ρ →
      x ∈ e '' (Metric.ball y δ ×ˢ (univ : Set ℝ)) := by
    let O : Set (N.space × X.space) :=
      Set.ofPred fun q => ∃ z : N.space, dist z q.1 < δ ∧ ∃ t : ℝ, e (z, t) = q.2
    have hO : IsOpen O := by
      have hm : IsOpenMap (Prod.map (id : N.space → N.space) e) :=
        IsOpenMap.id.prodMap he.isOpenMap
      have h := hm (Set.ofPred fun p : N.space × (N.space × ℝ) => dist p.2.1 p.1 < δ)
        (isOpen_lt ((continuous_fst.comp continuous_snd).dist continuous_fst) continuous_const)
      convert h using 1
      ext q
      constructor
      · rintro ⟨z, hz, t, h⟩
        exact ⟨(q.1, (z, t)), hz, Prod.ext rfl h⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.2.1, hp, p.2.2, rfl⟩
    have hg : IsCompact (range fun y : N.space => (y, e (y, 0))) :=
      isCompact_range (continuous_id.prodMk (e.continuous.comp
        (continuous_id.prodMk continuous_const)))
    have hsub : range (fun y : N.space => (y, e (y, 0))) ⊆ O := by
      rintro _ ⟨y, rfl⟩
      exact ⟨y, by rw [dist_self]; exact hδ, 0, rfl⟩
    obtain ⟨ρ, hρ, h⟩ := hg.exists_thickening_subset_open hO hsub
    refine ⟨ρ, hρ, fun y x hx => ?_⟩
    have hq : (y, x) ∈ Metric.thickening ρ (range fun y : N.space => (y, e (y, 0))) := by
      refine Metric.mem_thickening_iff.mpr ⟨(y, e (y, 0)), ⟨y, rfl⟩, ?_⟩
      rw [Prod.dist_eq, dist_self]
      exact max_lt hρ hx
    obtain ⟨z, hz, t, ht⟩ := h hq
    exact ⟨(z, t), ⟨hz, mem_univ _⟩, ht⟩
  obtain ⟨ρ, hρ, hρm⟩ := hρ
  let AX : X.space → Set X.space := fun x => (chartAt (Fiber (d+1)) x).source
  obtain ⟨δ', hδ', hr'⟩ := lebesgue_number_lemma_of_metric (c := AX) isCompact_univ
    (fun x => (chartAt (Fiber (d+1)) x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source (Fiber (d+1)) x⟩)
  let chosen' (x : X.space) := (hr' x (mem_univ x)).choose
  have hchosen' (x : X.space) : Metric.ball x δ' ⊆ AX (chosen' x) :=
    (hr' x (mem_univ x)).choose_spec
  have : Nonempty (N.space × ℝ) := ⟨(Classical.arbitrary _, 0)⟩
  have hinj (y y' : N.space) (h : e (y, 0) = e (y', 0)) : y = y' :=
    congrArg Prod.fst (he.injective h)
  let ψ (x : X.space) : OpenPartialHomeomorph X.space (Fiber (d+1)) :=
    if h : ∃ y : N.space, e (y, 0) = x then productChart e he (φ h.choose)
    else chartAt (Fiber (d+1)) (chosen' x)
  have hψ (y : N.space) : ψ (e (y, 0)) = productChart e he (φ y) := by
    have h : ∃ y' : N.space, e (y', 0) = e (y, 0) := ⟨y, rfl⟩
    change dite _ _ _ = _
    rw [dite_eq_left h, hinj _ _ h.choose_spec]
  let η := min ρ δ'
  have hη : 0 < η := lt_min hρ hδ'
  have hsource (x : X.space) : Metric.ball x η ⊆ (ψ x).source := by
    by_cases h : ∃ y : N.space, e (y, 0) = x
    · obtain ⟨y, rfl⟩ := h
      rw [hψ, productChart_source]
      intro z hz
      obtain ⟨p, hp, rfl⟩ := hρm y z (lt_of_lt_of_le hz (min_le_left _ _))
      exact ⟨p, ⟨hchosen y hp.1, mem_univ _⟩, rfl⟩
    · change _ ⊆ (dite _ _ _ : OpenPartialHomeomorph X.space (Fiber (d+1))).source
      rw [dite_eq_right h]
      exact (Metric.ball_subset_ball (min_le_right _ _)).trans (hchosen' x)
  let CX : TangentChartCover X :=
    { U := fun w => Metric.ball w (η/3)
      open_U := fun _ => Metric.isOpen_ball
      covers := fun w _ => mem_iUnion.mpr ⟨w, Metric.mem_ball_self (by positivity)⟩
      charts := ψ
      chart_contains := fun x w hx z hz => by
        apply hsource x
        rw [Metric.mem_ball] at hx hz ⊢
        have h := dist_triangle z w x
        rw [dist_comm w x] at h
        linarith }
  have huc : UniformContinuous (fun y : N.space => e (y, 0)) :=
    CompactSpace.uniformContinuous_of_continuous
      (e.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨τ, hτ, hτm⟩ := Metric.uniformContinuous_iff.mp huc (η/3) (by positivity)
  let τ' := min τ (δ/3)
  have hτ' : 0 < τ' := lt_min hτ (by positivity)
  let CN : TangentChartCover N :=
    { U := fun y => Metric.ball y τ'
      open_U := fun _ => Metric.isOpen_ball
      covers := fun y _ => mem_iUnion.mpr ⟨y, Metric.mem_ball_self hτ'⟩
      charts := φ
      chart_contains := fun x w hx z hz => by
        apply hchosen x
        have h' : τ' ≤ δ/3 := min_le_right _ _
        rw [Metric.mem_ball] at hx hz ⊢
        have h := dist_triangle z w x
        rw [dist_comm w x] at h
        linarith }
  refine ⟨CN, CX, fun y => ⟨e (y, 0), ?_⟩, fun y u w => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hτm (lt_of_lt_of_le hz (min_le_left _ _))
  have hc : CX.charts (e (y, 0)) = productChart e he (CN.charts y) := hψ y
  rw [hc]
  exact ⟨productChart_apply e he _ (y, 0), productChart_symm_apply e he _ u w,
    fun p => productChart_apply e he _ p⟩

include he in
theorem isTangentPullback_zeroSlice (q : ℕ) (c : StableCochain (q+1)) (hc : IsStableCocycle c)
    (a : rationalCohomology X.space (q+1)) (h : IsTangentPullback X q c a) :
    IsTangentPullback N q c (rationalCohomologyMap (zeroSlice e) (q+1) a) := by
  obtain ⟨CN, CX, hU, hchart⟩ := exists_compatibleCovers e he
  rw [tangentPullback_iff hc] at h ⊢
  obtain ⟨C, hC⟩ := h
  refine ⟨CN, ?_⟩
  rw [hC, C.pullback_independent CX]
  let z := simplicialFreeCohomologyClass (stableCochainDesc c hc)
  let φ := smallSingularSubcomplex_map (zeroSlice e) CN.U CX.U hU
  have hcls : CN.classifying ≫ germClassifying_stabilize d = φ ≫ CX.classifying := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_)
    let pN : TangentChartSimplex N n.unop := CN.chartSimplex s
    let pX : TangentChartSimplex X n.unop := CX.chartSimplex (φ.app n s)
    have hbase (x : Weight n.unop) : pX.baseMap x = e (pN.baseMap x, 0) := rfl
    have hg : GermEquivalent pX.germBar (GermBarSimplex.stabilize pN.germBar) := by
      refine (GermBarSimplex.stabilizes_iff pN.germBar pX.germBar).mp ?_
      intro i j
      have hN := pN.germBar_isTangent i j
      have hX := pX.germBar_isTangent i j
      have hproj : Tendsto (fun z : Weight n.unop × Fiber (d+1) => (z.1, Fin.init z.2))
          (germNeighborhood (d+1) n.unop) (germNeighborhood d n.unop) :=
        FiberGermRepresentative.realProjection_tendsto (X := Weight n.unop) d
      filter_upwards [hX, hproj.eventually hN] with w hw hw'
      let x := w.1
      let yi : N.space := pN.baseMap (Convexity.StdSimplex.single i)
      let yj : N.space := pN.baseMap (Convexity.StdSimplex.single j)
      have hXi : pX.charts i = CX.charts (e (yi, 0)) := rfl
      have hXj : pX.charts j = CX.charts (e (yj, 0)) := rfl
      have hNi : pN.charts i = CN.charts yi := rfl
      have hNj : pN.charts j = CN.charts yj := rfl
      let u := CN.charts yi (pN.baseMap x) + Fin.init w.2
      have h₁ : pX.charts i (pX.baseMap x) = realSnoc d (CN.charts yi (pN.baseMap x), 0) := by
        rw [hXi, hbase]
        exact (hchart yi 0 0).2.2 (pN.baseMap x, 0)
      have h₂ : realSnoc d (CN.charts yi (pN.baseMap x), 0) + w.2 =
          realSnoc d (u, w.2 (Fin.last d)) := by
        refine funext fun k => ?_
        refine Fin.lastCases ?_ (fun k => ?_) k
        · simp [realSnoc]
        · simp [realSnoc, u, Fin.init]
      have h₃ : (pX.charts i).symm (realSnoc d (u, w.2 (Fin.last d))) =
          e ((CN.charts yi).symm u, w.2 (Fin.last d)) := by
        rw [hXi]
        exact (hchart yi u (w.2 (Fin.last d))).2.1
      have h₄ (p : N.space × ℝ) : pX.charts j (e p) = realSnoc d (CN.charts yj p.1, p.2) := by
        rw [hXj]
        exact (hchart yj 0 0).2.2 p
      rw [hw]
      refine Prod.ext (congrArg Prod.fst hw').symm ?_
      have hw'' := congrArg Prod.snd hw'
      change ((pN.germBar i j).coordinates (w.1, Fin.init w.2)).2 =
        (-CN.charts yj (pN.baseMap x) + CN.charts yj ((CN.charts yi).symm u)) at hw''
      change -pX.charts j (pX.baseMap x) + pX.charts j ((pX.charts i).symm
          (pX.charts i (pX.baseMap x) + w.2)) =
        Fin.snoc ((pN.germBar i j).coordinates (w.1, Fin.init w.2)).2 (w.2 (Fin.last d))
      rw [h₁, h₂, h₃, h₄, hbase, h₄, hw'']
      refine funext fun k => ?_
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp [realSnoc]
      · simp [realSnoc]
    change (germClassifying_stabilize d).app n pN.germBar.arrows = pX.germBar.arrows
    refine Eq.trans ?_ (GermBarSimplex.arrows_congr hg).symm
    exact (GermBarSimplex.arrows_stabilize pN.germBar_valid).symm
  have hstable : CN.stableClassifying = φ ≫ CX.stableClassifying := by
    have hw : germClassifying_stabilize d ≫ germClassifying_toStable (d+1) =
        germClassifying_toStable d := by
      have h := Limits.colimit.w (Functor.ofSequence germClassifying_stabilize)
        (homOfLE (Nat.le_succ d))
      rw [Functor.ofSequence_map_homOfLE_succ] at h
      exact h
    unfold TangentChartCover.stableClassifying
    rw [← hw, ← Category.assoc, hcls]
    exact Category.assoc _ _ _
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (CN.homologyIso (q+1)).toLinearEquiv.surjective x
  change (CX.pullback (q+1) z) (rationalHomologyMap (zeroSlice e) (q+1) ((CN.homologyIso (q+1)).hom y)) =
    CN.pullback (q+1) z ((CN.homologyIso (q+1)).hom y)
  have hn := ConcreteCategory.congr_hom (smallSingularSubcomplexHomologyIso_map (zeroSlice e)
    CN.U CX.U CN.open_U CN.covers CX.open_U CX.covers hU (q+1)) y
  change (CX.homologyIso (q+1)).hom (homologyMap (freeSimplicialComplexMap φ) (q+1) y) =
    rationalHomologyMap (zeroSlice e) (q+1) ((CN.homologyIso (q+1)).hom y) at hn
  rw [← hn]
  refine (CX.pullback_apply (q+1) z _).trans (Eq.trans ?_ (CN.pullback_apply (q+1) z y).symm)
  have hm : homologyMap (freeSimplicialComplexMap φ) (q+1) ≫
      homologyMap (freeSimplicialComplexMap CX.stableClassifying) (q+1) =
        homologyMap (freeSimplicialComplexMap CN.stableClassifying) (q+1) := by
    rw [hstable]
    exact (homologyMap_comp _ _ _).symm.trans
      (congrArg (fun m => homologyMap m (q+1)) (freeSimplicialComplexMap_comp_exact _ _)).symm
  exact congrArg z (ConcreteCategory.congr_hom hm y)

include he in
theorem isHirzebruchLClass_zeroSlice (i : ℕ) (a : rationalCohomology X.space (4*i))
    (h : IsHirzebruchLClass X i a) :
    IsHirzebruchLClass N i (rationalCohomologyMap (zeroSlice e) (4*i) a) := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨fun j => rationalCohomologyMap (zeroSlice e) _ (p j), fun j => ?_,
    hirzebruchClassFromPontryagin_pullback (zeroSlice e) i i p⟩
  obtain ⟨c, hc, hn, ha⟩ := hp j
  exact ⟨c, hc, hn, isTangentPullback_zeroSlice e he (4*(j.val+1)-1) c hc (p j) ha⟩

end Novikov.PontryaginDef
