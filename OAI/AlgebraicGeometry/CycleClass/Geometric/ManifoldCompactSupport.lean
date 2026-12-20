module

public import OAI.AlgebraicGeometry.CycleClass.Geometric.EuclideanCompactSupport
public import OAI.AlgebraicGeometry.CycleClass.Geometric.CompactSupportCharts
public import OAI.AlgebraicGeometry.CycleClass.Geometric.CompactChartCover
public import OAI.AlgebraicGeometry.CycleClass.Geometric.FiniteSupportAssembly

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.ManifoldCompactSupport.Cycles

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section OneChart

variable (p : ℕ) {X : TopCat.{0}} [T2Space X]
variable (e : OpenPartialHomeomorph X (Fin p → ℝ)) (K : Set X)
variable (hK : IsCompact K) (hKs : K ⊆ e.source)

include e hK hKs

theorem isZero_realChart_compactSupport (n : ℕ) (hn : p < n) :
    IsZero (HomologyWithSupports.Cycles.singularHomologyWithSupport X K n) :=
  (EuclideanCompactSupport.Cycles.isZero_euclidean_compactSupport p (e '' K)
    (CompactSupportCharts.Cycles.compactSupportChart_image_isCompact (Y := TopCat.of (Fin p → ℝ)) e K hK hKs)
    n hn).of_iso
      (CompactSupportCharts.Cycles.compactSupportChartHomologyIso (Y := TopCat.of (Fin p → ℝ)) e K hK hKs n)

theorem realChart_compactSupport_eq_zero_of_pointwise
    (a : HomologyWithSupports.Cycles.singularHomologyWithSupport X K p)
    (ha : ∀ x (hx : x ∈ K), LocalHomologyPresheaf.Cycles.localHomologyToPoint X K x hx p a = 0) : a = 0 := by
  let q := CompactSupportCharts.Cycles.compactSupportChartHomologyIso (Y := TopCat.of (Fin p → ℝ)) e K hK hKs (p)
  have hz : q.hom a = 0 := by
    apply EuclideanCompactSupport.Cycles.euclidean_compactSupport_eq_zero_of_pointwise p (e '' K)
      (CompactSupportCharts.Cycles.compactSupportChart_image_isCompact (Y := TopCat.of (Fin p → ℝ)) e K hK hKs)
    rintro y ⟨x, hx, rfl⟩
    have hs := ConcreteCategory.congr_hom
      (CompactSupportCharts.Cycles.compactSupportChartHomologyIso_toPoint (Y := TopCat.of (Fin p → ℝ))
        e K hK hKs p x hx) a
    change LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of (Fin p → ℝ)) (e '' K) (e x) _ (p)
        (q.hom a) =
      (LocalHomologyCharts.Cycles.openPartialHomeomorphLocalHomologyIso (Y := TopCat.of (Fin p → ℝ))
        e x (hKs hx) p).hom (LocalHomologyPresheaf.Cycles.localHomologyToPoint X K x hx p a) at hs
    rw [hs, ha x hx, map_zero]
  apply q.toLinearEquiv.injective
  change q.hom a = q.hom 0
  rw [hz, map_zero]

def realChartCompactSupportClass : HomologyWithSupports.Cycles.singularHomologyWithSupport X K p :=
  (CompactSupportCharts.Cycles.compactSupportChartHomologyIso (Y := TopCat.of (Fin p → ℝ)) e K hK hKs p).inv
    (ConvexSupportHomology.Cycles.realCompactSupportClass p (e '' K)
      (CompactSupportCharts.Cycles.compactSupportChart_image_isCompact (Y := TopCat.of (Fin p → ℝ)) e K hK hKs))

theorem realChartCompactSupportClass_atPoint (x : X) (hx : x ∈ K) :
    LocalHomologyPresheaf.Cycles.localHomologyToPoint X K x hx p (realChartCompactSupportClass p e K hK hKs) =
      (LocalHomologyCharts.Cycles.openPartialHomeomorphLocalHomologyIso (Y := TopCat.of (Fin p → ℝ))
        e x (hKs hx) p).inv (ClosedBall.Cycles.realCoordinatePointClass p (e x)) := by
  let q := CompactSupportCharts.Cycles.compactSupportChartHomologyIso (Y := TopCat.of (Fin p → ℝ)) e K hK hKs (p)
  let l := LocalHomologyCharts.Cycles.openPartialHomeomorphLocalHomologyIso (Y := TopCat.of (Fin p → ℝ))
    e x (hKs hx) (p)
  let c := ConvexSupportHomology.Cycles.realCompactSupportClass p (e '' K)
    (CompactSupportCharts.Cycles.compactSupportChart_image_isCompact (Y := TopCat.of (Fin p → ℝ)) e K hK hKs)
  have hs := ConcreteCategory.congr_hom
    (CompactSupportCharts.Cycles.compactSupportChartHomologyIso_toPoint (Y := TopCat.of (Fin p → ℝ))
      e K hK hKs p x hx) (q.inv c)
  change LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of (Fin p → ℝ)) (e '' K) (e x) _ (p)
      (q.hom (q.inv c)) = l.hom (LocalHomologyPresheaf.Cycles.localHomologyToPoint X K x hx p (q.inv c)) at hs
  have hq : q.hom (q.inv c) = c := q.toLinearEquiv.apply_symm_apply c
  rw [hq, ConvexSupportHomology.Cycles.realCompactSupportClass_atPoint] at hs
  apply l.toLinearEquiv.injective
  change l.hom (LocalHomologyPresheaf.Cycles.localHomologyToPoint X K x hx p (q.inv c)) =
    l.hom (l.inv (ClosedBall.Cycles.realCoordinatePointClass p (e x)))
  rw [show l.hom (l.inv (ClosedBall.Cycles.realCoordinatePointClass p (e x))) =
      ClosedBall.Cycles.realCoordinatePointClass p (e x) from l.toLinearEquiv.apply_symm_apply _]
  exact hs.symm

end OneChart

variable (p : ℕ) {M : Type} [TopologicalSpace M] [T2Space M]
variable [ChartedSpace (Fin p → ℝ) M]

theorem isZero_realManifold_compactSupport (K : Set M) (hK : IsCompact K)
    (n : ℕ) (hn : p < n) :
    IsZero (HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of M) K n) := by
  obtain ⟨s, r, C, hcover, hC⟩ := CompactChartCover.Cycles.exists_compact_chart_decomposition (Fin p → ℝ) hK
  have hsource (i : M) (hi : i ∈ s) : C i ⊆ (chartAt (Fin p → ℝ) i).source :=
    (hC i hi).2.2.2.1.trans (CompactChartCover.Cycles.chartClosedBallDomain_subset_source (Fin p → ℝ) i (r i))
  rw [hcover]
  apply FiniteSupportAssembly.Cycles.finiteSupportUnion_isZero (TopCat.of M) s C (p)
    (fun i hi => (hC i hi).2.1) _ n hn
  intro i hi P hP hPC m hm
  exact isZero_realChart_compactSupport p (X := TopCat.of M)
    (chartAt (Fin p → ℝ) i) P hP (hPC.trans (hsource i hi)) m hm

theorem realManifold_compactSupport_eq_zero_of_pointwise (K : Set M) (hK : IsCompact K) :
    ∀ a : HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of M) K (p),
      (∀ x (hx : x ∈ K), LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) K x hx p a = 0) → a = 0 := by
  obtain ⟨s, r, C, hcover, hC⟩ := CompactChartCover.Cycles.exists_compact_chart_decomposition (Fin p → ℝ) hK
  have hsource (i : M) (hi : i ∈ s) : C i ⊆ (chartAt (Fin p → ℝ) i).source :=
    (hC i hi).2.2.2.1.trans (CompactChartCover.Cycles.chartClosedBallDomain_subset_source (Fin p → ℝ) i (r i))
  rw [hcover]
  apply FiniteSupportAssembly.Cycles.finiteSupportUnion_eq_zero_of_pointwise (TopCat.of M) s C (p)
    (fun i hi => (hC i hi).2.1)
  · intro i hi P hP hPC m hm
    exact isZero_realChart_compactSupport p (X := TopCat.of M)
      (chartAt (Fin p → ℝ) i) P hP (hPC.trans (hsource i hi)) m hm
  · intro i hi P hP hPC a ha
    exact realChart_compactSupport_eq_zero_of_pointwise p (X := TopCat.of M)
      (chartAt (Fin p → ℝ) i) P hP (hPC.trans (hsource i hi)) a ha

theorem realManifold_compactSupport_point_ext (K : Set M) (hK : IsCompact K)
    {a b : HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of M) K (p)}
    (hab : ∀ x (hx : x ∈ K),
      LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) K x hx p a =
        LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) K x hx p b) : a = b :=
  FiniteSupportAssembly.Cycles.supportPointwise_ext (TopCat.of M) K (p)
    (realManifold_compactSupport_eq_zero_of_pointwise p K hK) a b hab

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.ManifoldCompactSupport.Cycles
