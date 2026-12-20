module

public import OAI.AlgebraicGeometry.CycleClass.Geometric.ManifoldCompactSupport
public import OAI.AlgebraicGeometry.CycleClass.Geometric.LocalChartMaps
public import OAI.AlgebraicGeometry.CycleClass.Geometric.LocalDerivativeHomology
public import OAI.AlgebraicGeometry.CycleClass.Geometric.Point

@[expose] public section

namespace Novikov

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Topology
open OAI.AlgebraicGeometry.CycleClass.Geometric

variable (d : ℕ) {M : Type} [TopologicalSpace M]

def centeredChart (e : OpenPartialHomeomorph M (Fin d → ℝ)) (x : M) :
    OpenPartialHomeomorph M (Fin d → ℝ) :=
  e.transHomeomorph (Homeomorph.addRight (-(e x)))

def centeredChange (e e' : OpenPartialHomeomorph M (Fin d → ℝ)) (z : Fin d → ℝ) :
    OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ) :=
  ((Homeomorph.addRight z).transOpenPartialHomeomorph (e.symm.trans e')).transHomeomorph
    (Homeomorph.addRight (-(e.symm.trans e') z))

variable (e e' : OpenPartialHomeomorph M (Fin d → ℝ))

theorem centeredChart_apply (x u : M) : centeredChart d e x u = e u - e x :=
  (sub_eq_add_neg _ _).symm

theorem centeredChart_at_point (x : M) : centeredChart d e x x = 0 := by
  rw [centeredChart_apply, sub_self]

theorem centeredChart_symm_apply (x : M) (v : Fin d → ℝ) :
    (centeredChart d e x).symm v = e.symm (v + e x) := by
  change e.symm (v + -(-e x)) = _
  rw [neg_neg]

theorem centeredChart_target (x : M) :
    (centeredChart d e x).target = (fun v => v + e x) ⁻¹' e.target := by
  ext v
  change (v + -(-e x) ∈ e.target) ↔ (v + e x ∈ e.target)
  rw [neg_neg]

theorem centeredChange_apply (z v : Fin d → ℝ) :
    centeredChange d e e' z v = (e.symm.trans e') (v + z) - (e.symm.trans e') z :=
  (sub_eq_add_neg _ _).symm

theorem centeredChange_symm_apply (z v : Fin d → ℝ) :
    (centeredChange d e e' z).symm v =
      (e.symm.trans e').symm (v + (e.symm.trans e') z) - z := by
  change (e.symm.trans e').symm (v + -(-(e.symm.trans e') z)) + -z = _
  simp only [neg_neg, sub_eq_add_neg]

theorem centeredChart_transition (x : M) (hx : x ∈ e.source) :
    (centeredChart d e x).symm.trans (centeredChart d e' x) = centeredChange d e e' (e x) := by
  apply OpenPartialHomeomorph.ext
  · intro v
    change centeredChart d e' x ((centeredChart d e x).symm v) = _
    rw [centeredChart_apply, centeredChart_symm_apply, centeredChange_apply]
    change e' (e.symm (v + e x)) - e' x = e' (e.symm (v + e x)) - e' (e.symm (e x))
    rw [e.left_inv hx]
  · intro v
    change centeredChart d e x ((centeredChart d e' x).symm v) = _
    rw [centeredChart_apply, centeredChart_symm_apply, centeredChange_symm_apply]
    change e (e'.symm (v + e' x)) - e x = e (e'.symm (v + e' (e.symm (e x)))) - e x
    rw [e.left_inv hx]
  · ext v
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      centeredChart_target, Set.mem_inter_iff, Set.mem_preimage, centeredChart_symm_apply]
    rfl

theorem differentiableAt_of_det_fderiv_ne_zero (f : (Fin d → ℝ) → (Fin d → ℝ)) (z : Fin d → ℝ)
    (h : (fderiv ℝ f z).det ≠ 0) : DifferentiableAt ℝ f z := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact (hasFDerivAt_of_subsingleton f z (𝕜 := ℝ)).differentiableAt
  · by_contra hf
    rw [fderiv_zero_of_not_differentiableAt hf] at h
    change LinearMap.det (0 : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) ≠ 0 at h
    rw [LinearMap.det_zero, Module.finrank_fin_fun, zero_pow hd.ne'] at h
    exact h rfl

theorem centeredChange_hasFDerivAt (z : Fin d → ℝ)
    (h : DifferentiableAt ℝ (e.symm.trans e') z) :
    HasFDerivAt (centeredChange d e e' z) (fderiv ℝ (e.symm.trans e') z) 0 := by
  have hfun : (centeredChange d e e' z : (Fin d → ℝ) → (Fin d → ℝ)) =
      fun v => (e.symm.trans e') (v + z) - (e.symm.trans e') z :=
    funext (centeredChange_apply d e e' z)
  rw [hfun]
  have hd : HasFDerivAt (e.symm.trans e') (fderiv ℝ (e.symm.trans e') z) (0 + z) := by
    simpa only [zero_add] using h.hasFDerivAt
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
    (hd.comp 0 ((hasFDerivAt_id (𝕜 := ℝ) (0 : Fin d → ℝ)).add_const z)).sub_const
      ((e.symm.trans e') z)

theorem localIso_eq_id_of_det_pos
    (f : OpenPartialHomeomorph (Fin d → ℝ) (Fin d → ℝ))
    (hsource : (0 : Fin d → ℝ) ∈ f.source) (hzero : f 0 = 0)
    (L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (hf : HasFDerivAt f L 0) (hL : 0 < L.det) (n : ℕ) :
    (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo
      (X := TopCat.of (Fin d → ℝ)) (Y := TopCat.of (Fin d → ℝ))
      f 0 0 hsource hzero n).hom = 𝟙 _ := by
  let L' := L.toContinuousLinearEquivOfDetNeZero hL.ne'
  have hL' : 0 < LinearMap.det L'.toLinearEquiv.toLinearMap := hL
  have hf' : HasFDerivAt f (L' : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) 0 := hf
  obtain ⟨r, hr, hc, he, hball, hlocal⟩ :=
    LocalDerivativeHomology.Cycles.exists_derivative_localHomology_eq_excision f L' hL' hf'
      (f.open_source.mem_nhds hsource) f.continuousOn n
  let i := LocalExcision.Cycles.localExcisionHomologyIso (TopCat.of (Fin d → ℝ)) (Metric.ball 0 r) 0
    (by simpa using hr) Metric.isOpen_ball n
  apply (cancel_epi i.hom).mp
  rw [Category.comp_id]
  change HomologicalComplex.homologyMap
      (LocalExcision.Cycles.localExcisionChainMap (TopCat.of (Fin d → ℝ)) (Metric.ball 0 r) 0 _) n ≫
      _ = i.hom
  rw [LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_restriction
    (X := TopCat.of (Fin d → ℝ)) (Y := TopCat.of (Fin d → ℝ)) f (Metric.ball 0 r) hball]
  have hm : LocalChartMaps.Cycles.openPartialRestrictionMap
      (X := TopCat.of (Fin d → ℝ)) (Y := TopCat.of (Fin d → ℝ))
      f (Metric.ball 0 r) hball = LocalDerivativeHomology.Cycles.translatedBallMap f r hc := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    change f x.val = f x.val - f 0
    rw [hzero, sub_zero]
  have hmap :
      LocalChartMaps.Cycles.injectiveLocalHomologyMapTo
        (LocalChartMaps.Cycles.openPartialRestrictionMap
          (X := TopCat.of (Fin d → ℝ)) (Y := TopCat.of (Fin d → ℝ))
          f (Metric.ball 0 r) hball)
        (LocalChartMaps.Cycles.openPartialRestrictionMap_injective
          (X := TopCat.of (Fin d → ℝ)) (Y := TopCat.of (Fin d → ℝ))
          f (Metric.ball 0 r) hball)
        (LocalDerivativeHomology.Cycles.ballZero (Fin d → ℝ) r hr) 0 hzero n =
      LocalDerivativeHomology.Cycles.translatedBallLocalHomologyMap f L' r hr hc he n := by
    unfold LocalChartMaps.Cycles.injectiveLocalHomologyMapTo
      LocalDerivativeHomology.Cycles.translatedBallLocalHomologyMap
    exact LocalChartMaps.Cycles.relativeSingularHomologyMap_congr hm _ _ n
  exact hmap.trans hlocal

variable [T1Space M]

def chartIso (x : M) (hx : x ∈ e.source) (n : ℕ) :
    LocalHomology.Cycles.localSingularHomology (TopCat.of M) x n ≅
      LocalHomology.Cycles.localSingularHomology (TopCat.of (Fin d → ℝ)) 0 n :=
  LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo
    (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ))
    (centeredChart d e x) x 0 hx (centeredChart_at_point d e x) n

def chartLocalClass (x : M) (hx : x ∈ e.source) :
    LocalHomology.Cycles.localSingularHomology (TopCat.of M) x d :=
  (chartIso d e x hx d).inv ((RealLocalHomology.Cycles.topIso d).inv (1 : ℤ))

theorem chartIso_hom_eq_translation (x : M) (hx : x ∈ e.source) (n : ℕ) :
    (chartIso d e x hx n).hom =
      (LocalHomologyCharts.Cycles.openPartialHomeomorphLocalHomologyIso
        (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) e x hx n).hom ≫
        (ClosedBall.Cycles.localTranslationHomologyIso (Fin d → ℝ) (e x) n).hom := by
  let i := LocalExcision.Cycles.localExcisionHomologyIso (TopCat.of M) e.source x hx e.open_source n
  apply (cancel_epi i.hom).mp
  have hxc : x ∈ (centeredChart d e x).source := hx
  change HomologicalComplex.homologyMap
      (LocalExcision.Cycles.localExcisionChainMap (TopCat.of M) (centeredChart d e x).source x hxc) n ≫
        (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo
          (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ))
          (centeredChart d e x) x 0 hxc (centeredChart_at_point d e x) n).hom =
    HomologicalComplex.homologyMap
      (LocalExcision.Cycles.localExcisionChainMap (TopCat.of M) e.source x hx) n ≫ _
  rw [LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_source
    (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ))]
  rw [← Category.assoc, LocalChartMaps.Cycles.openPartialLocalHomology_source
    (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) e x hx n]
  unfold LocalChartMaps.Cycles.injectiveLocalHomologyMapTo
    LocalChartMaps.Cycles.injectiveLocalHomologyMap ClosedBall.Cycles.localTranslationHomologyIso
  rw [LocalHomology.Cycles.relativeSingularHomologyIso_hom]
  refine Eq.trans ?_ (LocalHomology.Cycles.relativeSingularHomologyMap_comp _ _ _ _ n).symm
  apply LocalChartMaps.Cycles.relativeSingularHomologyMap_congr
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro u
  change e u.val + -(e x) = e u.val - e x
  exact (sub_eq_add_neg _ _).symm

theorem chartLocalClass_eq_coordinate (x : M) (hx : x ∈ e.source) :
    chartLocalClass d e x hx =
      (LocalHomologyCharts.Cycles.openPartialHomeomorphLocalHomologyIso
        (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) e x hx d).inv
          (ClosedBall.Cycles.realCoordinatePointClass d (e x)) := by
  have h : chartIso d e x hx d =
      LocalHomologyCharts.Cycles.openPartialHomeomorphLocalHomologyIso
          (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) e x hx d ≪≫
        ClosedBall.Cycles.localTranslationHomologyIso (Fin d → ℝ) (e x) d :=
    Iso.ext (chartIso_hom_eq_translation d e x hx d)
  unfold chartLocalClass
  rw [h]
  rfl

variable [T2Space M] [ChartedSpace (Fin d → ℝ) M]

omit [T1Space M] in
theorem existsUnique_fundamentalClass_of_compatible
    (μ : ∀ x : M, LocalHomology.Cycles.localSingularHomology (TopCat.of M) x d)
    (hμ : ∀ x : M, ∃ V ∈ 𝓝 x, ∀ C ⊆ V, IsCompact C →
      ∃ a : HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of M) C d,
        ∀ y (hy : y ∈ C),
          LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) C y hy d a = μ y)
    (K : Set M) (hK : IsCompact K) :
    ∃! a : HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of M) K d,
      ∀ x (hx : x ∈ K),
        LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) K x hx d a = μ x := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin d → ℝ) M
  choose V hV hμV using hμ
  have h (x : M) : ∃ N ∈ 𝓝 x, N ⊆ V x ∧ IsCompact N := local_compact_nhds (hV x)
  choose N hN hNV hNc using h
  obtain ⟨s, _, hs⟩ := hK.elim_nhds_subcover N (fun x _ => hN x)
  have hcover : (⋃ i ∈ s, K ∩ N i) = K := by
    apply Set.Subset.antisymm
    · exact Set.iUnion₂_subset fun _ _ => Set.inter_subset_left
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact Set.mem_iUnion₂.mpr ⟨i, hi, hx, hxi⟩
  have hex := FiniteSupportAssembly.Cycles.finiteSupportUnion_glue (TopCat.of M) s
    (fun i => K ∩ N i) d (fun i _ => hK.inter_right (hNc i).isClosed)
    (fun _ _ P hP _ => ManifoldCompactSupport.Cycles.realManifold_compactSupport_eq_zero_of_pointwise d P hP)
    μ (fun i _ => hμV i (K ∩ N i) (fun _ hy => hNV i hy.2) (hK.inter_right (hNc i).isClosed))
  rw [hcover] at hex
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ha, fun b hb => ?_⟩
  apply ManifoldCompactSupport.Cycles.realManifold_compactSupport_point_ext d K hK
  intro x hx
  rw [ha x hx, hb x hx]

def PositivelyOriented (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Fin d → ℝ) M] : Prop :=
  ∀ e ∈ atlas (Fin d → ℝ) M, ∀ e' ∈ atlas (Fin d → ℝ) M, ∀ z ∈ (e.symm.trans e').source,
    0 < (fderiv ℝ (e.symm.trans e') z).det

omit [T2Space M] in
theorem chartIso_hom_eq (hpos : PositivelyOriented d M)
    (he : e ∈ atlas (Fin d → ℝ) M) (he' : e' ∈ atlas (Fin d → ℝ) M)
    (x : M) (hx : x ∈ e.source) (hx' : x ∈ e'.source) (n : ℕ) :
    (chartIso d e x hx n).hom = (chartIso d e' x hx' n).hom := by
  have hz : e x ∈ (e.symm.trans e').source := by
    change e x ∈ e.target ∧ e.symm (e x) ∈ e'.source
    exact ⟨e.map_source hx, by simpa only [e.left_inv hx] using hx'⟩
  have hdet := hpos e he e' he' (e x) hz
  apply (cancel_epi (chartIso d e x hx n).inv).mp
  rw [Iso.inv_hom_id]
  symm
  unfold chartIso
  have hinv := LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_symm_hom
    (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) (centeredChart d e x) x 0 hx
    (centeredChart_at_point d e x) n
  refine (congrArg (fun f => f ≫ (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo
    (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) (centeredChart d e' x) x 0 hx'
    (centeredChart_at_point d e' x) n).hom) hinv.symm).trans ?_
  refine (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_comp _ _ _ _ _ _ _ _ _ n).trans ?_
  have h0 : (0 : Fin d → ℝ) ∈ (centeredChange d e e' (e x)).source := by
    change (0 : Fin d → ℝ) + e x ∈ (e.symm.trans e').source
    rwa [zero_add]
  have h00 : centeredChange d e e' (e x) 0 = 0 := by
    rw [centeredChange_apply, zero_add, sub_self]
  calc
    _ = (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo
          (X := TopCat.of (Fin d → ℝ)) (Y := TopCat.of (Fin d → ℝ))
          (centeredChange d e e' (e x)) 0 0 h0 h00 n).hom :=
      congrArg Iso.hom (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_congr
        (X := TopCat.of (Fin d → ℝ)) (Y := TopCat.of (Fin d → ℝ))
        (centeredChart_transition d e e' x hx) 0 0 _ _ _ _ n)
    _ = 𝟙 _ := localIso_eq_id_of_det_pos d _ h0 h00 _
      (centeredChange_hasFDerivAt d e e' (e x)
        (differentiableAt_of_det_fderiv_ne_zero d _ _ hdet.ne')) hdet n

omit [T2Space M] in
theorem chartLocalClass_eq (hpos : PositivelyOriented d M)
    (he : e ∈ atlas (Fin d → ℝ) M) (he' : e' ∈ atlas (Fin d → ℝ) M)
    (x : M) (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    chartLocalClass d e x hx = chartLocalClass d e' x hx' := by
  have h : chartIso d e x hx d = chartIso d e' x hx' d :=
    Iso.ext (chartIso_hom_eq d e e' hpos he he' x hx hx' d)
  unfold chartLocalClass
  rw [h]

def orientedLocalClass (x : M) :
    LocalHomology.Cycles.localSingularHomology (TopCat.of M) x d :=
  chartLocalClass d (chartAt (Fin d → ℝ) x) x (mem_chart_source (Fin d → ℝ) x)

theorem existsUnique_orientedFundamentalClass (hpos : PositivelyOriented d M)
    (K : Set M) (hK : IsCompact K) :
    ∃! a : HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of M) K d,
      ∀ x (hx : x ∈ K),
        LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) K x hx d a =
          orientedLocalClass d x := by
  refine existsUnique_fundamentalClass_of_compatible d (orientedLocalClass d) (fun x => ?_) K hK
  refine ⟨(chartAt (Fin d → ℝ) x).source, chart_source_mem_nhds (Fin d → ℝ) x, fun C hCs hC => ?_⟩
  refine ⟨ManifoldCompactSupport.Cycles.realChartCompactSupportClass d (X := TopCat.of M)
    (chartAt (Fin d → ℝ) x) C hC hCs, fun y hy => ?_⟩
  rw [ManifoldCompactSupport.Cycles.realChartCompactSupportClass_atPoint,
    ← chartLocalClass_eq_coordinate d (chartAt (Fin d → ℝ) x) y (hCs hy)]
  exact chartLocalClass_eq d _ _ hpos (chart_mem_atlas (Fin d → ℝ) x)
    (chart_mem_atlas (Fin d → ℝ) y) y (hCs hy) (mem_chart_source (Fin d → ℝ) y)

end

end Novikov
