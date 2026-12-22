module

public import NovikovDefinitions.SmoothHirzebruchClass
public import Novikov.PontryaginTangentComparison
public import Novikov.SymmetricSignatureAssemblyPreimage
public import Novikov.AssemblyInjectivity
public import Novikov.HirzebruchClass
public import Novikov.CupNaturality

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Filter Set Topology Convexity HomologicalComplex
open scoped Simplicial MonoidalCategory Matrix Manifold ContDiff

namespace Novikov.PontryaginDef

theorem contDiffOn_chartTransition {V : Type} [TopologicalSpace V] {m : ℕ} [ChartedSpace (Fiber m) V]
    {e e' : OpenPartialHomeomorph V (Fiber m)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fiber m) ∞ V)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fiber m) ∞ V) :
    ContDiffOn ℝ ∞ (e' ∘ e.symm) (e.symm.trans e').source := by
  have h := (IsManifold.compatible_of_mem_maximalAtlas he he').1
  simpa [contDiffPregroupoid] using h

structure SmoothChartSimplex (V : Type) [TopologicalSpace V] (m : ℕ) [ChartedSpace (Fiber m) V]
    (n : SimplexCategory) where
  simplex : (TopCat.toSSet.obj (TopCat.of V)).obj (op n)
  charts : Fin (n.len+1) → OpenPartialHomeomorph V (Fiber m)
  smooth : ∀ i, charts i ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fiber m) ∞ V
  image_mem : ∀ i x, (TopCat.of V).toSSetObjEquiv (op n) simplex x ∈ (charts i).source

namespace SmoothChartSimplex

variable {V : Type} [TopologicalSpace V] {m : ℕ} [ChartedSpace (Fiber m) V] {n k : SimplexCategory}

def point (p : SmoothChartSimplex V m n) (x : Weight n) : V :=
  (TopCat.of V).toSSetObjEquiv (op n) p.simplex x

theorem continuous_point (p : SmoothChartSimplex V m n) : Continuous p.point :=
  ((TopCat.of V).toSSetObjEquiv (op n) p.simplex).continuous

theorem point_mem (p : SmoothChartSimplex V m n) (i : Fin (n.len+1)) (x : Weight n) :
    p.point x∈(p.charts i).source := p.image_mem i x

theorem extensionality (p p' : SmoothChartSimplex V m n)
    (h : p.simplex=p'.simplex) (hc : p.charts=p'.charts) : p=p' := by
  cases p
  cases p'
  cases h
  cases hc
  rfl

def restrict (f : k ⟶ n) (p : SmoothChartSimplex V m n) : SmoothChartSimplex V m k where
  simplex := (TopCat.toSSet.obj (TopCat.of V)).map f.op p.simplex
  charts i := p.charts (f i)
  smooth i := p.smooth (f i)
  image_mem i x := by
    rw [TopCat.toSSetObjEquiv_naturality_apply]
    exact p.image_mem (f i) (weightMap f x)

theorem point_restrict (f : k ⟶ n) (p : SmoothChartSimplex V m n) (x : Weight k) :
    (p.restrict f).point x=p.point (weightMap f x) := by
  unfold point restrict
  rw [TopCat.toSSetObjEquiv_naturality_apply]
  rfl

def coordinate (p : SmoothChartSimplex V m n) (i : Fin (n.len+1)) (x : Weight n) : Fiber m :=
  p.charts i (p.point x)

theorem coordinate_mem (p : SmoothChartSimplex V m n) (i j : Fin (n.len+1)) (x : Weight n) :
    p.coordinate i x∈((p.charts i).symm.trans (p.charts j)).source := by
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨(p.charts i).map_source (p.image_mem i x),?_⟩
  change (p.charts i).symm (p.charts i (p.point x))∈(p.charts j).source
  rw [(p.charts i).left_inv (p.point_mem i x)]
  exact p.point_mem j x

def derivativeMap (p : SmoothChartSimplex V m n) (i j : Fin (n.len+1)) (x : Weight n) :
    Fiber m →L[ℝ] Fiber m :=
  fderiv ℝ (p.charts j ∘ (p.charts i).symm) (p.coordinate i x)

theorem continuous_derivativeMap (p : SmoothChartSimplex V m n) (i j : Fin (n.len+1)) :
    Continuous (p.derivativeMap i j) := by
  have hc : Continuous (p.coordinate i) :=
    (p.charts i).continuousOn.comp_continuous p.continuous_point (p.image_mem i)
  exact ((contDiffOn_chartTransition (p.smooth i) (p.smooth j)).continuousOn_fderiv_of_isOpen
    ((p.charts i).symm.trans (p.charts j)).open_source (by simp)).comp_continuous hc
      (p.coordinate_mem i j)

theorem differentiableAt_transition (p : SmoothChartSimplex V m n) (i j : Fin (n.len+1)) (x : Weight n) :
    DifferentiableAt ℝ (p.charts j ∘ (p.charts i).symm) (p.coordinate i x) :=
  ((contDiffOn_chartTransition (p.smooth i) (p.smooth j)).contDiffAt
    (((p.charts i).symm.trans (p.charts j)).open_source.mem_nhds (p.coordinate_mem i j x))).differentiableAt
      (by simp)

def matrixOfMap (m : ℕ) : (Fiber m →L[ℝ] Fiber m) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix'.toLinearMap ∘ₗ ContinuousLinearMap.coeLM ℝ

def derivative (p : SmoothChartSimplex V m n) : LinearBarSimplex m n := fun i j =>
  ⟨fun x => matrixOfMap m (p.derivativeMap i j x),
    (LinearMap.continuous_of_finiteDimensional (matrixOfMap m)).comp (p.continuous_derivativeMap i j)⟩

theorem derivative_mulVec (p : SmoothChartSimplex V m n) (i j : Fin (n.len+1)) (x : Weight n)
    (v : Fiber m) : p.derivative i j x *ᵥ v=p.derivativeMap i j x v := by
  change LinearMap.toMatrix' (p.derivativeMap i j x : Fiber m →ₗ[ℝ] Fiber m) *ᵥ v=_
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem derivativeMap_self (p : SmoothChartSimplex V m n) (i : Fin (n.len+1)) (x : Weight n) :
    p.derivativeMap i i x=ContinuousLinearMap.id ℝ (Fiber m) := by
  have h : (p.charts i ∘ (p.charts i).symm) =ᶠ[𝓝 (p.coordinate i x)] id := by
    filter_upwards [(p.charts i).open_target.mem_nhds
      ((p.charts i).map_source (p.image_mem i x))] with z hz
    exact (p.charts i).right_inv hz
  unfold derivativeMap
  rw [h.fderiv_eq,fderiv_id]

theorem derivativeMap_trans (p : SmoothChartSimplex V m n) (i j l : Fin (n.len+1)) (x : Weight n) :
    p.derivativeMap i l x=(p.derivativeMap j l x).comp (p.derivativeMap i j x) := by
  have h : (p.charts l ∘ (p.charts i).symm) =ᶠ[𝓝 (p.coordinate i x)]
      (p.charts l ∘ (p.charts j).symm) ∘ (p.charts j ∘ (p.charts i).symm) := by
    filter_upwards [((p.charts i).symm.trans (p.charts j)).open_source.mem_nhds
      (p.coordinate_mem i j x)] with z hz
    rw [OpenPartialHomeomorph.trans_source] at hz
    change p.charts l ((p.charts i).symm z)=
      p.charts l ((p.charts j).symm (p.charts j ((p.charts i).symm z)))
    rw [(p.charts j).left_inv hz.2]
  have he : (p.charts j ∘ (p.charts i).symm) (p.coordinate i x)=p.coordinate j x := by
    change p.charts j ((p.charts i).symm (p.charts i (p.point x)))=p.charts j (p.point x)
    rw [(p.charts i).left_inv (p.point_mem i x)]
  unfold derivativeMap
  rw [h.fderiv_eq,fderiv_comp _ (he ▸ p.differentiableAt_transition j l x)
    (p.differentiableAt_transition i j x),he]

theorem isLinearBarSimplex_derivative (p : SmoothChartSimplex V m n) :
    IsLinearBarSimplex p.derivative := by
  constructor
  · intro i x
    change LinearMap.toMatrix' (p.derivativeMap i i x : Fiber m →ₗ[ℝ] Fiber m)=1
    rw [p.derivativeMap_self]
    exact LinearMap.toMatrix'_id
  · intro i j l x
    change LinearMap.toMatrix' (p.derivativeMap i l x : Fiber m →ₗ[ℝ] Fiber m)=
      LinearMap.toMatrix' (p.derivativeMap j l x : Fiber m →ₗ[ℝ] Fiber m) *
        LinearMap.toMatrix' (p.derivativeMap i j x : Fiber m →ₗ[ℝ] Fiber m)
    rw [p.derivativeMap_trans i j l,←LinearMap.toMatrix'_comp]
    rfl

theorem linearRestricts_derivative (f : k ⟶ n) (p : SmoothChartSimplex V m n) :
    LinearRestricts f p.derivative (p.restrict f).derivative := by
  intro i j x
  change matrixOfMap m (fderiv ℝ (p.charts (f j) ∘ (p.charts (f i)).symm)
      (p.charts (f i) ((p.restrict f).point x)))=
    matrixOfMap m (fderiv ℝ (p.charts (f j) ∘ (p.charts (f i)).symm)
      (p.charts (f i) (p.point (weightMap f x))))
  rw [point_restrict]

end SmoothChartSimplex

def smoothChartNerve (V : Type) [TopologicalSpace V] (m : ℕ) [ChartedSpace (Fiber m) V] : SSet.{0} where
  obj n := SmoothChartSimplex V m n.unop
  map f := TypeCat.ofHom (SmoothChartSimplex.restrict f.unop)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro p
    apply SmoothChartSimplex.extensionality
    · change (TopCat.toSSet.obj (TopCat.of V)).map (𝟙 n) p.simplex=p.simplex
      exact ConcreteCategory.congr_hom ((TopCat.toSSet.obj (TopCat.of V)).map_id n) p.simplex
    · rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    apply SmoothChartSimplex.extensionality
    · change (TopCat.toSSet.obj (TopCat.of V)).map (f≫g) p.simplex=
        (TopCat.toSSet.obj (TopCat.of V)).map g ((TopCat.toSSet.obj (TopCat.of V)).map f p.simplex)
      rw [Functor.map_comp]
      rfl
    · rfl

variable {V : Type} [TopologicalSpace V] {m : ℕ} [ChartedSpace (Fiber m) V]

def smoothChartNerveForget : smoothChartNerve V m ⟶ TopCat.toSSet.obj (TopCat.of V) where
  app _ := TypeCat.ofHom SmoothChartSimplex.simplex
  naturality _ _ _ := rfl

def smoothNerveCochain {q : ℕ} (c : LinearStableCochain q) :
    simplicialCochains (smoothChartNerve V m) q :=
  fun s => c m (SmoothChartSimplex.derivative (n:=⦋q⦌) s)

theorem smoothNerveCochain_closed {q : ℕ} {c : LinearStableCochain q} (hc : IsLinearStableCocycle c) :
    simplicialCoboundary (smoothNerveCochain (V:=V) (m:=m) c)=0 := by
  funext s
  let p : SmoothChartSimplex V m ⦋q+1⦌ := s
  exact hc.2 m p.derivative (fun i => (p.restrict (SimplexCategory.δ i)).derivative)
    p.isLinearBarSimplex_derivative (fun i => (p.restrict (SimplexCategory.δ i)).isLinearBarSimplex_derivative)
    (fun i => p.linearRestricts_derivative (SimplexCategory.δ i))

def SmoothChartSimplex.mix {n : SimplexCategory} (p p' : SmoothChartSimplex V m n)
    (h : p.simplex=p'.simplex) (t : Fin (n.len+1) → Fin 2) : SmoothChartSimplex V m n where
  simplex := p.simplex
  charts i := if t i=0 then p.charts i else p'.charts i
  smooth i := by
    split_ifs
    · exact p.smooth i
    · exact p'.smooth i
  image_mem i x := by
    split_ifs
    · exact p.image_mem i x
    · rw [h]
      exact p'.image_mem i x

theorem smoothChartNerve_sameSimplex {S : SSet.{0}} (f g : S ⟶ smoothChartNerve V m)
    (h : f≫smoothChartNerveForget=g≫smoothChartNerveForget)
    (n : SimplexCategoryᵒᵖ) (z : S.obj n) : (f.app n z).simplex=(g.app n z).simplex := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app h n) z
  exact he

def smoothChartNerveMix {S : SSet.{0}} (f g : S ⟶ smoothChartNerve V m)
    (h : f≫smoothChartNerveForget=g≫smoothChartNerveForget) :
    S ⊗ Δ[1] ⟶ smoothChartNerve V m where
  app n := TypeCat.ofHom fun z =>
    SmoothChartSimplex.mix (f.app n z.1) (g.app n z.1)
      (smoothChartNerve_sameSimplex f g h n z.1)
      (SSet.stdSimplex.asOrderHom z.2)
  naturality n k a := by
    apply ConcreteCategory.hom_ext
    intro z
    have hf : f.app k (S.map a z.1)=(f.app n z.1).restrict a.unop :=
      ConcreteCategory.congr_hom (f.naturality a) z.1
    have hg : g.app k (S.map a z.1)=(g.app n z.1).restrict a.unop :=
      ConcreteCategory.congr_hom (g.naturality a) z.1
    change SmoothChartSimplex.mix (f.app k (S.map a z.1)) (g.app k (S.map a z.1))
      (smoothChartNerve_sameSimplex f g h k (S.map a z.1))
      (SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.obj ⦋1⦌).map a z.2)) =
      (SmoothChartSimplex.mix (f.app n z.1) (g.app n z.1)
        (smoothChartNerve_sameSimplex f g h n z.1) (SSet.stdSimplex.asOrderHom z.2)).restrict a.unop
    apply SmoothChartSimplex.extensionality
    · change (f.app k (S.map a z.1)).simplex=(TopCat.toSSet.obj (TopCat.of V)).map a (f.app n z.1).simplex
      exact congrArg (fun p : SmoothChartSimplex V m k.unop => p.simplex) hf
    · funext i
      change (if SSet.stdSimplex.asOrderHom z.2 (a.unop i)=0 then
        (f.app k (S.map a z.1)).charts i else (g.app k (S.map a z.1)).charts i) =
        (if SSet.stdSimplex.asOrderHom z.2 (a.unop i)=0 then (f.app n z.1).charts (a.unop i)
          else (g.app n z.1).charts (a.unop i))
      rw [hf,hg]
      rfl

def smoothChartNerveHomotopy {S : SSet.{0}} (f g : S ⟶ smoothChartNerve V m)
    (h : f≫smoothChartNerveForget=g≫smoothChartNerveForget) :
    SSet.Homotopy f g where
  h := smoothChartNerveMix f g h
  h₀ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply SmoothChartSimplex.extensionality
    · rfl
    · funext i
      change (if (0 : Fin 2)=0 then (f.app n x).charts i else (g.app n x).charts i)=(f.app n x).charts i
      rw [ite_eq_left rfl]
  h₁ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply SmoothChartSimplex.extensionality
    · exact smoothChartNerve_sameSimplex f g h n x
    · funext i
      change (if (1 : Fin 2)=0 then (f.app n x).charts i else (g.app n x).charts i)=(g.app n x).charts i
      rw [ite_eq_right (by decide)]
  rel := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact x.1.property.elim

structure SmoothChartCover (V : Type) [TopologicalSpace V] (m : ℕ) [ChartedSpace (Fiber m) V] where
  U : V → Set V
  open_U : ∀ x, IsOpen (U x)
  covers : (Set.univ : Set V) ⊆ ⋃ x,U x
  charts : V → OpenPartialHomeomorph V (Fiber m)
  smooth : ∀ x, charts x ∈ IsManifold.maximalAtlas 𝓘(ℝ,Fiber m) ∞ V
  chart_contains : ∀ x y, x∈U y → U y ⊆ (charts x).source

theorem exists_smoothChartCover (V : Type) [TopologicalSpace V] [TopologicalSpace.MetrizableSpace V]
    (m : ℕ) [ChartedSpace (Fiber m) V] [IsManifold 𝓘(ℝ,Fiber m) ∞ V] :
    Nonempty (SmoothChartCover V m) := by
  let : MetricSpace V := TopologicalSpace.metrizableSpaceMetric V
  let T (x : V) : Set ℝ := {r | r≤1 ∧ ∃ y : V, Metric.ball x r⊆(chartAt (Fiber m) y).source}
  have hb (x : V) : BddAbove (T x) := ⟨1,fun r hr => hr.1⟩
  have hpos (x : V) : ∃ r∈T x, 0<r := by
    obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (chartAt (Fiber m) x).open_source x (mem_chart_source _ x)
    exact ⟨min r 1,⟨min_le_right _ _,x,(Metric.ball_subset_ball (min_le_left _ _)).trans hs⟩,
      lt_min hr one_pos⟩
  let ρ (x : V) : ℝ := sSup (T x)
  have hρ (x : V) : 0<ρ x := by
    obtain ⟨r,hr,h0⟩ := hpos x
    exact h0.trans_le (le_csSup (hb x) hr)
  have hlip (x y : V) : ρ y-dist x y≤ρ x := by
    have h : ρ y≤ρ x+dist x y := by
      obtain ⟨r,hr,_⟩ := hpos y
      refine csSup_le ⟨r,hr⟩ fun s hs => ?_
      obtain ⟨hs1,z,hz⟩ := hs
      have hm : s-dist x y∈T x := by
        refine ⟨by linarith [dist_nonneg (x:=x) (y:=y)],z,fun w hw => hz ?_⟩
        rw [Metric.mem_ball] at hw ⊢
        linarith [dist_triangle w x y]
      have := le_csSup (hb x) hm
      change s-dist x y≤ρ x at this
      linarith
    linarith
  have hchart (x : V) : ∃ y : V, Metric.ball x (ρ x/2)⊆(chartAt (Fiber m) y).source := by
    obtain ⟨r,hr,hlt⟩ := exists_lt_of_lt_csSup (let ⟨r,hr,_⟩ := hpos x; ⟨r,hr⟩)
      (show ρ x/2<sSup (T x) by change ρ x/2<ρ x; linarith [hρ x])
    obtain ⟨_,y,hy⟩ := hr
    exact ⟨y,(Metric.ball_subset_ball hlt.le).trans hy⟩
  choose a ha using hchart
  refine ⟨⟨fun x => Metric.ball x (ρ x/8),fun _ => Metric.isOpen_ball,?_,
    fun x => chartAt (Fiber m) (a x),fun x => IsManifold.chart_mem_maximalAtlas _,?_⟩⟩
  · intro x _
    exact Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self (by linarith [hρ x])⟩
  · intro x y hx z hz
    apply ha x
    rw [Metric.mem_ball] at hx hz ⊢
    have h1 := hlip x y
    have h2 := dist_triangle z y x
    rw [dist_comm y x] at h2
    linarith [hρ y]

namespace SmoothChartCover

variable (C : SmoothChartCover V m)

abbrev small : (TopCat.toSSet.obj (TopCat.of V)).Subcomplex :=
  smallSingularSubcomplex (TopCat.of V) C.U

def chartSimplex {n : SimplexCategory} (s : C.small.obj (op n)) : SmoothChartSimplex V m n where
  simplex := s.val
  charts i := C.charts ((TopCat.of V).toSSetObjEquiv (op n) s.val (StdSimplex.single i))
  smooth _ := C.smooth _
  image_mem i x := by
    obtain ⟨j,hj⟩ := s.property
    exact C.chart_contains _ _ (hj (Set.mem_range_self (StdSimplex.single i))) (hj (Set.mem_range_self x))

def sectionMap : (C.small : SSet.{0}) ⟶ smoothChartNerve V m where
  app n := TypeCat.ofHom (C.chartSimplex (n:=n.unop))
  naturality n k f := by
    apply ConcreteCategory.hom_ext
    intro s
    apply SmoothChartSimplex.extensionality
    · rfl
    · funext i
      change C.charts ((TopCat.of V).toSSetObjEquiv k ((TopCat.toSSet.obj (TopCat.of V)).map f s.val)
          (StdSimplex.single i))=
        C.charts ((TopCat.of V).toSSetObjEquiv n s.val (StdSimplex.single (f.unop i)))
      erw [TopCat.toSSetObjEquiv_naturality_apply]
      rw [StdSimplex.map_single]
      rfl

def homologyIso (q : ℕ) :
    (freeSimplicialComplex (C.small : SSet.{0})).homology q ≅ rationalHomology (TopCat.of V) q :=
  smallSingularSubcomplexHomologyIso (T:=TopCat.of V) C.U C.open_U C.covers q

def tangentClass {q : ℕ} (c : LinearStableCochain q) : rationalCohomology (TopCat.of V) q :=
  (C.homologyIso q).toLinearEquiv.symm.dualMap
    (simplicialClassPullback C.sectionMap q (simplicialFreeCohomologyClass (smoothNerveCochain c)))

theorem tangentClass_apply {q : ℕ} (c : LinearStableCochain q)
    (z : (freeSimplicialComplex (C.small : SSet.{0})).homology q) :
    C.tangentClass c ((C.homologyIso q).hom z)=
      simplicialFreeCohomologyClass (smoothNerveCochain c)
        (homologyMap (freeSimplicialComplexMap C.sectionMap) q z) := by
  change simplicialClassPullback C.sectionMap q (simplicialFreeCohomologyClass (smoothNerveCochain c))
    ((C.homologyIso q).toLinearEquiv.symm ((C.homologyIso q).toLinearEquiv z))=_
  rw [LinearEquiv.symm_apply_apply,simplicialClassPullback_apply_homology]

end SmoothChartCover

theorem exists_smoothTangentClass_extension {d q : ℕ} (M : ClosedOrientedManifold.{0} d)
    (hM : IsSmoothAtlas M)
    {V : Type} [TopologicalSpace V] [TopologicalSpace.MetrizableSpace V] [ChartedSpace (Fiber (d+1)) V]
    [IsManifold 𝓘(ℝ,Fiber (d+1)) ∞ V] (j : C(M.space,V))
    (P : ∀ e : OpenPartialHomeomorph M.space (Fiber d), IsSmoothChart M e → e.source.Nonempty →
      OpenPartialHomeomorph V (Fiber (d+1)))
    (hP : ∀ e he hn, P e he hn∈IsManifold.maximalAtlas 𝓘(ℝ,Fiber (d+1)) ∞ V)
    (hsource : ∀ e he hn y, y∈e.source → j y∈(P e he hn).source)
    (hderiv : ∀ e he hn e' he' hn' y, y∈e.source → y∈e'.source → ∀ v : Fiber (d+1),
      fderiv ℝ (P e' he' hn' ∘ (P e he hn).symm) (P e he hn (j y)) v=
        Fin.snoc (α:=fun _ => ℝ) (fderiv ℝ (e' ∘ e.symm) (e y) (Fin.init v)) (v (Fin.last d)))
    {c : LinearStableCochain (q+1)} (hc : IsLinearStableCocycle c)
    {a : rationalCohomology M.space (q+1)} (h : IsSmoothTangentPullback M q c a) :
    ∃ A : rationalCohomology (TopCat.of V) (q+1),
      rationalCohomologyMap (TopCat.ofHom j : M.space ⟶ TopCat.of V) (q+1) A=a := by
  obtain ⟨b,hb,C,hC,corr,hcorr⟩ := h
  let := M.charts
  have : IsManifold 𝓘(ℝ,Fiber d) ∞ M.space := hM
  obtain ⟨D⟩ := exists_smoothChartCover V (d+1)
  refine ⟨D.tangentClass c,?_⟩
  let σ : (C.small : SSet.{0}) ⟶ smoothChartNerve M.space d :=
    { app := fun n => TypeCat.ofHom fun s =>
        { simplex := s.val
          charts := (C.chartSimplex s).charts
          smooth := fun _ => hC _
          image_mem := (C.chartSimplex s).image_mem }
      naturality := fun n k f => by
        apply ConcreteCategory.hom_ext
        intro s
        apply SmoothChartSimplex.extensionality
        · rfl
        · exact congrArg TangentChartSimplex.charts (C.chartSimplex_natural f.unop s) }
  have hn {n : SimplexCategory} (s : C.small.obj (op n)) (i : Fin (n.len+1)) :
      ((C.chartSimplex s).charts i).source.Nonempty :=
    ⟨_,(C.chartSimplex s).image_mem i (StdSimplex.single 0)⟩
  let τ : (C.small : SSet.{0}) ⟶ smoothChartNerve V (d+1) :=
    { app := fun n => TypeCat.ofHom fun s =>
        { simplex := (TopCat.toSSet.map (TopCat.ofHom j : M.space ⟶ TopCat.of V)).app n s.val
          charts := fun i => P ((C.chartSimplex s).charts i) (hC _) (hn s i)
          smooth := fun i => hP _ _ _
          image_mem := fun i x => hsource _ _ _ _ ((C.chartSimplex s).image_mem i x) }
      naturality := fun n k f => by
        apply ConcreteCategory.hom_ext
        intro s
        apply SmoothChartSimplex.extensionality
        · rfl
        · funext i
          have e := congrFun (congrArg TangentChartSimplex.charts (C.chartSimplex_natural f.unop s)) i
          change P _ _ _=P ((C.chartSimplex s).charts (f.unop i)) _ _
          congr 1 }
  have hστ : cochainPullback τ (smoothNerveCochain c)=cochainPullback σ (smoothNerveCochain c) := by
    funext s
    let p : SmoothChartSimplex M.space d ⦋q+1⦌ := σ.app _ s
    let p' : SmoothChartSimplex V (d+1) ⦋q+1⦌ := τ.app _ s
    refine (hc.1 d p.derivative p'.derivative p.isLinearBarSimplex_derivative
      p'.isLinearBarSimplex_derivative ?_).symm
    intro i k x v
    rw [p.derivative_mulVec,p'.derivative_mulVec]
    exact hderiv _ _ _ _ _ _ _ (p.image_mem i x) (p.image_mem k x) v
  have hκM := smoothNerveCochain_closed (V:=M.space) (m:=d) hc
  have hκV := smoothNerveCochain_closed (V:=V) (m:=d+1) hc
  have h1 : (C.homologyIso (q+1)).toLinearEquiv.dualMap a=
      simplicialClassPullback τ (q+1) (simplicialFreeCohomologyClass (smoothNerveCochain c)) := by
    have hab : cochainPullback C.small.ι (simplicialCochainValues (TopCat.toSSet.obj M.space) (q+1) b.1)-
        cochainPullback σ (smoothNerveCochain c)=simplicialCoboundary corr := by
      funext s
      let p : SmoothChartSimplex M.space d ⦋q+1⦌ := σ.app _ s
      exact hcorr s p.derivative p.isLinearBarSimplex_derivative
        (fun i k x v => p.derivative_mulVec i k x v)
    have he := simplicialClass_eq_of_sub_coboundary corr hab
    rw [C.cocycleClass_pullback,hb,←simplicialClassPullback_classes σ _ hκM] at he
    rw [he,simplicialClassPullback_classes σ _ hκM,←hστ,←simplicialClassPullback_classes τ _ hκV]
  let U' : M.space×V → Set M.space := fun x => C.U x.1∩j⁻¹' D.U x.2
  have hU (i : M.space×V) : IsOpen (U' i) := (C.open_U _).inter ((D.open_U _).preimage j.continuous)
  have hcU : (Set.univ : Set M.space) ⊆ ⋃ i,U' i := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (C.covers hx)
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (D.covers (Set.mem_univ (j x)))
    exact Set.mem_iUnion.mpr ⟨(i,k),hi,hk⟩
  let R := smallSingularSubcomplex M.space U'
  have hR : R ≤ C.small := by
    intro n s hs
    obtain ⟨i,hi⟩ := hs
    exact ⟨i.1,hi.trans inter_subset_left⟩
  have hmapU : ∀ i, ∃ k, (TopCat.ofHom j : M.space ⟶ TopCat.of V) '' U' i ⊆ D.U k :=
    fun i => ⟨i.2,Set.image_subset_iff.mpr inter_subset_right⟩
  let iR : (R : SSet.{0}) ⟶ C.small := SSet.Subcomplex.homOfLE hR
  let jR : (R : SSet.{0}) ⟶ D.small :=
    smallSingularSubcomplex_map (TopCat.ofHom j : M.space ⟶ TopCat.of V) U' D.U hmapU
  let f := iR ≫ τ
  let g := jR ≫ D.sectionMap
  have hfg : f≫smoothChartNerveForget=g≫smoothChartNerveForget := by
    have hf : f≫smoothChartNerveForget=
        R.ι≫TopCat.toSSet.map (TopCat.ofHom j : M.space ⟶ TopCat.of V) := rfl
    have hg : g≫smoothChartNerveForget=
        R.ι≫TopCat.toSSet.map (TopCat.ofHom j : M.space ⟶ TopCat.of V) := rfl
    rw [hf,hg]
  have hmap := freeSimplicialHomologyMap_homotopy (smoothChartNerveHomotopy f g hfg) (q+1)
  have hcomp {T T' T'' : SSet.{0}} (u : T ⟶ T') (w : T' ⟶ T'') :
      homologyMap (freeSimplicialComplexMap (u≫w)) (q+1) =
        homologyMap (freeSimplicialComplexMap u) (q+1) ≫ homologyMap (freeSimplicialComplexMap w) (q+1) := by
    rw [freeSimplicialComplexMap_comp_exact,homologyMap_comp]
  let e := smallSingularSubcomplexHomologyIso U' hU hcU (q+1)
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := e.toLinearEquiv.surjective z
  change D.tangentClass c (rationalHomologyMap (TopCat.ofHom j : M.space ⟶ TopCat.of V) (q+1) (e.hom w))=
    a (e.hom w)
  have hz : (C.homologyIso (q+1)).hom (homologyMap (freeSimplicialComplexMap iR) (q+1) w)=e.hom w :=
    ConcreteCategory.congr_hom
      (smallSingularSubcomplexHomologyIso_natural C.U U' C.open_U C.covers hU hcU hR (q+1)) w
  have hj : (D.homologyIso (q+1)).hom (homologyMap (freeSimplicialComplexMap jR) (q+1) w)=
      rationalHomologyMap (TopCat.ofHom j : M.space ⟶ TopCat.of V) (q+1) (e.hom w) :=
    ConcreteCategory.congr_hom (smallSingularSubcomplexHomologyIso_map
      (TopCat.ofHom j : M.space ⟶ TopCat.of V) U' D.U hU hcU D.open_U D.covers hmapU (q+1)) w
  rw [←hj,D.tangentClass_apply,←hz]
  change _=((C.homologyIso (q+1)).toLinearEquiv.dualMap a)
    (homologyMap (freeSimplicialComplexMap iR) (q+1) w)
  rw [h1,simplicialClassPullback_apply_homology]
  have hf : homologyMap (freeSimplicialComplexMap τ) (q+1)
      (homologyMap (freeSimplicialComplexMap iR) (q+1) w)=
        homologyMap (freeSimplicialComplexMap f) (q+1) w :=
    (ConcreteCategory.congr_hom (hcomp iR τ) w).symm
  have hg : homologyMap (freeSimplicialComplexMap D.sectionMap) (q+1)
      (homologyMap (freeSimplicialComplexMap jR) (q+1) w)=
        homologyMap (freeSimplicialComplexMap g) (q+1) w :=
    (ConcreteCategory.congr_hom (hcomp jR D.sectionMap) w).symm
  rw [hf,hg,hmap]

def snocCoordinates (d : ℕ) : (Fiber d×ℝ) ≃L[ℝ] Fiber (d+1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.snoc (α:=fun _ => ℝ) p.1 p.2
      map_add' := fun p p' => by
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      map_smul' := fun r p => by
        ext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      invFun := fun v => (Fin.init (α:=fun _ => ℝ) v,v (Fin.last d))
      left_inv := fun p => by simp
      right_inv := fun v => Fin.snoc_init_self v }

section Collar

variable {W : TopCat.{0}} {A : Set W} (K : ManifoldCollar W A) {d : ℕ}
  (M : ClosedOrientedManifold.{0} d) (h : M.space ≅ TopCat.of A)

def collarParameter (t : Set.Ioo (0:ℝ) 1) : unitInterval := ⟨t.1,t.2.1.le,t.2.2.le⟩

def collarPoint (p : M.space×Set.Ioo (0:ℝ) 1) : ↥(Aᶜ) :=
  ⟨K.embed (h.hom p.1,collarParameter p.2),fun hm => by
    have := (K.embed_mem_boundary_iff _).mp hm
    exact p.2.2.1.ne' (congrArg Subtype.val this)⟩

theorem isOpenEmbedding_collarPoint : IsOpenEmbedding (collarPoint K M h) := by
  let H : M.space ≃ₜ A := TopCat.homeoOfIso h
  have hp : Continuous (fun t : Set.Ioo (0:ℝ) 1 => collarParameter t) :=
    continuous_subtype_val.subtype_mk _
  have hι : IsOpenEmbedding (fun t : Set.Ioo (0:ℝ) 1 => collarParameter t) := by
    refine .of_continuous_injective_isOpenMap hp ?_ ?_
    · intro s t he
      exact Subtype.ext (congrArg (fun u : unitInterval => (u:ℝ)) he)
    · intro O hO
      have he : (fun t : Set.Ioo (0:ℝ) 1 => collarParameter t) '' O=
          Subtype.val⁻¹' (Subtype.val '' O) := by
        ext u
        constructor
        · rintro ⟨t,ht,rfl⟩
          exact ⟨t,ht,rfl⟩
        · rintro ⟨t,ht,he⟩
          exact ⟨t,ht,Subtype.ext he⟩
      rw [he]
      exact (isOpen_Ioo.isOpenMap_subtype_val O hO).preimage continuous_subtype_val
  have hprod : IsOpenEmbedding (Prod.map H (fun t : Set.Ioo (0:ℝ) 1 => collarParameter t)) :=
    H.isOpenEmbedding.prodMap hι
  have hcont : Continuous (collarPoint K M h) :=
    ((continuous_subtype_val.comp K.chart.continuous).comp hprod.continuous).subtype_mk _
  refine .of_continuous_injective_isOpenMap hcont ?_ ?_
  · intro p p' he
    have he' : K.embed (Prod.map H (fun t : Set.Ioo (0:ℝ) 1 => collarParameter t) p)=
        K.embed (Prod.map H (fun t : Set.Ioo (0:ℝ) 1 => collarParameter t) p') := congrArg (Subtype.val : ↥(Aᶜ) → W) he
    exact hprod.injective (K.embed_injective he')
  · intro O hO
    let O' := Prod.map H (fun t : Set.Ioo (0:ℝ) 1 => collarParameter t) '' O
    have hO' : IsOpen O' := hprod.isOpenMap O hO
    have hopen : IsOpen (K.embed '' O') := by
      obtain ⟨U,hU,hUe⟩ := isOpen_induced_iff.mp (K.chart.isOpenMap O' hO')
      have he : K.embed '' O'=U∩K.neighborhood 1 := by
        ext z
        constructor
        · rintro ⟨p,hp,rfl⟩
          refine ⟨?_,p,?_,rfl⟩
          · have : K.chart p∈Subtype.val⁻¹' U := hUe.symm ▸ Set.mem_image_of_mem _ hp
            exact this
          · obtain ⟨y,_,rfl⟩ := hp
            exact y.2.2.2
        · rintro ⟨hz,p,_,rfl⟩
          have : K.chart p∈K.chart '' O' := hUe ▸ (show K.chart p∈Subtype.val⁻¹' U from hz)
          obtain ⟨p',hp',he⟩ := this
          exact ⟨p',hp',congrArg Subtype.val he⟩
      rw [he]
      exact hU.inter (K.neighborhood_open 1 le_rfl)
    have he : collarPoint K M h '' O=Subtype.val⁻¹' (K.embed '' O') := by
      ext z
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨_,⟨p,hp,rfl⟩,rfl⟩
      · rintro ⟨_,⟨p,hp,rfl⟩,he⟩
        exact ⟨p,hp,Subtype.ext he⟩
    rw [he]
    exact hopen.preimage continuous_subtype_val

instance : Nonempty (Set.Ioo (0:ℝ) 1) := ⟨⟨1/2,by norm_num,by norm_num⟩⟩

def collarCoordinates [Nonempty M.space] : OpenPartialHomeomorph (↥(Aᶜ)) (M.space×Set.Ioo (0:ℝ) 1) :=
  ((isOpenEmbedding_collarPoint K M h).toOpenPartialHomeomorph _).symm

def intervalCoordinate : OpenPartialHomeomorph (Set.Ioo (0:ℝ) 1) ℝ :=
  (isOpen_Ioo.isOpenEmbedding_subtypeVal).toOpenPartialHomeomorph Subtype.val

def collarChart [Nonempty M.space] (e : OpenPartialHomeomorph M.space (Fiber d)) :
    OpenPartialHomeomorph (↥(Aᶜ)) (Fiber (d+1)) :=
  (collarCoordinates K M h).trans
    ((e.prod intervalCoordinate).transHomeomorph (snocCoordinates d).toHomeomorph)

theorem collarCoordinates_point [Nonempty M.space] (p : M.space×Set.Ioo (0:ℝ) 1) :
    collarCoordinates K M h (collarPoint K M h p)=p :=
  (isOpenEmbedding_collarPoint K M h).toOpenPartialHomeomorph_left_inv _

theorem collarPoint_mem_coordinates [Nonempty M.space] (p : M.space×Set.Ioo (0:ℝ) 1) :
    collarPoint K M h p∈(collarCoordinates K M h).source :=
  ((isOpenEmbedding_collarPoint K M h).toOpenPartialHomeomorph _).map_source (Set.mem_univ p)

theorem collarChart_point [Nonempty M.space] (e : OpenPartialHomeomorph M.space (Fiber d))
    (y : M.space) (t : Set.Ioo (0:ℝ) 1) :
    collarChart K M h e (collarPoint K M h (y,t))=Fin.snoc (α:=fun _ => ℝ) (e y) t.1 := by
  change snocCoordinates d ((e.prod intervalCoordinate)
    (collarCoordinates K M h (collarPoint K M h (y,t))))=_
  rw [collarCoordinates_point]
  rfl

theorem collarPoint_mem_collarChart [Nonempty M.space] (e : OpenPartialHomeomorph M.space (Fiber d))
    (y : M.space) (hy : y∈e.source) (t : Set.Ioo (0:ℝ) 1) :
    collarPoint K M h (y,t)∈(collarChart K M h e).source := by
  refine ⟨collarPoint_mem_coordinates K M h _,?_⟩
  change collarCoordinates K M h (collarPoint K M h (y,t))∈(e.prod intervalCoordinate).source
  rw [collarCoordinates_point]
  exact ⟨hy,Set.mem_univ _⟩

theorem collarChart_symm_snoc [Nonempty M.space] (e : OpenPartialHomeomorph M.space (Fiber d))
    (u : Fiber d) (hu : u∈e.target) (t : Set.Ioo (0:ℝ) 1) :
    (collarChart K M h e).symm (Fin.snoc (α:=fun _ => ℝ) u t.1)=collarPoint K M h (e.symm u,t) := by
  have he : collarChart K M h e (collarPoint K M h (e.symm u,t))=Fin.snoc (α:=fun _ => ℝ) u t.1 := by
    rw [collarChart_point,e.right_inv hu]
  rw [←he]
  exact (collarChart K M h e).left_inv (collarPoint_mem_collarChart K M h e _ (e.map_target hu) t)

theorem fderiv_collarChart_transition [Nonempty M.space]
    [ChartedSpace (Fiber d) M.space] [IsManifold 𝓘(ℝ,Fiber d) ∞ M.space]
    {e e' : OpenPartialHomeomorph M.space (Fiber d)}
    (he : e∈IsManifold.maximalAtlas 𝓘(ℝ,Fiber d) ∞ M.space)
    (he' : e'∈IsManifold.maximalAtlas 𝓘(ℝ,Fiber d) ∞ M.space)
    (y : M.space) (hy : y∈e.source) (hy' : y∈e'.source) (t : Set.Ioo (0:ℝ) 1) (v : Fiber (d+1)) :
    fderiv ℝ (collarChart K M h e' ∘ (collarChart K M h e).symm)
        (Fin.snoc (α:=fun _ => ℝ) (e y) t.1) v=
      Fin.snoc (α:=fun _ => ℝ) (fderiv ℝ (e' ∘ e.symm) (e y) (Fin.init v)) (v (Fin.last d)) := by
  let L := snocCoordinates d
  let F : Fiber d×ℝ → Fiber d×ℝ := Prod.map (e' ∘ e.symm) id
  have hmem : e y∈(e.symm.trans e').source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨e.map_source hy,?_⟩
    change e.symm (e y)∈e'.source
    rw [e.left_inv hy]
    exact hy'
  have hpoint : L.symm (Fin.snoc (α:=fun _ => ℝ) (e y) t.1)=(e y,t.1) :=
    L.symm_apply_apply (e y,t.1)
  have hnhds : ((e.symm.trans e').source×ˢSet.Ioo (0:ℝ) 1)∈𝓝 (e y,t.1) :=
    prod_mem_nhds ((e.symm.trans e').open_source.mem_nhds hmem) (isOpen_Ioo.mem_nhds t.2)
  have heq : (collarChart K M h e' ∘ (collarChart K M h e).symm)
      =ᶠ[𝓝 (Fin.snoc (α:=fun _ => ℝ) (e y) t.1)] (L ∘ F ∘ L.symm) := by
    have := L.symm.continuous.continuousAt.preimage_mem_nhds (hpoint.symm ▸ hnhds)
    filter_upwards [this] with w hw
    obtain ⟨hw1,hw2⟩ := hw
    change (L.symm w).1∈(e.symm.trans e').source at hw1
    change (L.symm w).2∈Set.Ioo (0:ℝ) 1 at hw2
    rw [OpenPartialHomeomorph.trans_source] at hw1
    have hw' : Fin.snoc (α:=fun _ => ℝ) (L.symm w).1 (L.symm w).2=w := L.apply_symm_apply w
    have hsymm := collarChart_symm_snoc K M h e (L.symm w).1 hw1.1 ⟨_,hw2⟩
    rw [hw'] at hsymm
    change collarChart K M h e' ((collarChart K M h e).symm w)=_
    rw [hsymm,collarChart_point]
    rfl
  have hdiff : DifferentiableAt ℝ (e' ∘ e.symm) (e y) :=
    ((contDiffOn_chartTransition he he').contDiffAt
      ((e.symm.trans e').open_source.mem_nhds hmem)).differentiableAt (by simp)
  have hF : HasFDerivAt F ((fderiv ℝ (e' ∘ e.symm) (e y)).prodMap (ContinuousLinearMap.id ℝ ℝ))
      (e y,t.1) :=
    HasFDerivAt.prodMap (e y,t.1) hdiff.hasFDerivAt (hasFDerivAt_id t.1)
  have htot := L.hasFDerivAt.comp (Fin.snoc (α:=fun _ => ℝ) (e y) t.1)
    ((hpoint.symm ▸ hF).comp (Fin.snoc (α:=fun _ => ℝ) (e y) t.1) L.symm.hasFDerivAt)
  rw [heq.fderiv_eq,htot.fderiv]
  rfl

variable [T2Space W] [CompactSpace W] [SecondCountableTopology W]
  [ChartedSpace (Fiber (d+1)) (↥(Aᶜ))] [IsManifold 𝓘(ℝ,Fiber (d+1)) ∞ (↥(Aᶜ))]

def IsSmoothCollar : Prop :=
  ∀ [Nonempty M.space] (e : OpenPartialHomeomorph M.space (Fiber d)), IsSmoothChart M e →
    collarChart K M h e∈IsManifold.maximalAtlas 𝓘(ℝ,Fiber (d+1)) ∞ (↥(Aᶜ))

theorem exists_collaredPontryagin_extension (hM : IsSmoothAtlas M) (hK : IsSmoothCollar K M h)
    (i : ℕ) (a : rationalCohomology M.space (4*(i+1))) (ha : IsSmoothRationalPontryagin M i a) :
    ∃ aW : rationalCohomology W (4*(i+1)),
      rationalCohomologyMap (h.hom ≫ singularSubspaceIncl A) (4*(i+1)) aW=a := by
  obtain ⟨c,hc,_,ht⟩ := ha
  let := M.charts
  have : IsManifold 𝓘(ℝ,Fiber d) ∞ M.space := hM
  let half : Set.Ioo (0:ℝ) 1 := ⟨1/2,by norm_num,by norm_num⟩
  let j : C(M.space,↥(Aᶜ)) := ⟨fun x => collarPoint K M h (x,half),
    (isOpenEmbedding_collarPoint K M h).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hne (e : OpenPartialHomeomorph M.space (Fiber d)) (hn : e.source.Nonempty) : Nonempty M.space :=
    ⟨hn.some⟩
  obtain ⟨aV,haV⟩ := exists_smoothTangentClass_extension M hM (V:=↥(Aᶜ)) j
    (fun e _ hn => have := hne e hn; collarChart K M h e)
    (fun e he hn => have := hne e hn; hK e he)
    (fun e _ hn y hy => have := hne e hn; collarPoint_mem_collarChart K M h e y hy half)
    (fun e he hn e' he' hn' y hy hy' v => by
      have := hne e hn
      change fderiv ℝ (collarChart K M h e' ∘ (collarChart K M h e).symm)
        (collarChart K M h e (collarPoint K M h (y,half))) v=_
      rw [collarChart_point]
      exact fderiv_collarChart_transition K M h he he' y hy hy' half v)
    hc ht
  let E := K.interiorHomotopyEquiv
  let ι : TopCat.of (↥(Aᶜ)) ⟶ W := TopCat.ofHom E.toFun
  let r : W ⟶ TopCat.of (↥(Aᶜ)) := TopCat.ofHom E.invFun
  let J : M.space ⟶ TopCat.of (↥(Aᶜ)) := TopCat.ofHom j
  let g : M.space ⟶ W := h.hom ≫ singularSubspaceIncl A
  have h1 (n : ℕ) : rationalHomologyMap g n=rationalHomologyMap (J≫ι) n := by
    refine rationalHomologyMap_homotopy
      { toFun := fun z => K.embed (h.hom z.2,⟨(z.1:ℝ)/2,by
          constructor
          · exact div_nonneg z.1.2.1 (by norm_num)
          · have := z.1.2.2
            linarith⟩)
        continuous_toFun := ?_
        map_zero_left := ?_
        map_one_left := ?_ } _
    · refine (continuous_subtype_val.comp K.chart.continuous).comp
        ((h.hom.hom.continuous.comp continuous_snd).prodMk ?_)
      exact ((continuous_subtype_val.comp continuous_fst).div_const 2).subtype_mk _
    · intro x
      change K.embed (h.hom x,⟨(0:ℝ)/2,_⟩)=(h.hom x).val
      simp only [zero_div]
      exact K.zero_apply _
    · intro x
      rfl
  have h2 (n : ℕ) : rationalHomologyMap (J≫ι≫r) n=rationalHomologyMap J n := by
    obtain ⟨H⟩ := E.left_inv
    exact rationalHomologyMap_homotopy (H.comp (ContinuousMap.Homotopy.refl j)) _
  have h3 (n : ℕ) : rationalHomologyMap (g≫r) n=rationalHomologyMap J n := by
    rw [←h2,rationalHomologyMap_comp,h1,←rationalHomologyMap_comp,Category.assoc]
  refine ⟨rationalCohomologyMap r (4*(i+1)) aV,?_⟩
  rw [←haV]
  apply LinearMap.ext
  intro z
  change aV (rationalHomologyMap r _ (rationalHomologyMap g _ z))=aV (rationalHomologyMap J _ z)
  exact congrArg aV ((LinearMap.congr_fun (rationalHomologyMap_comp g r _) z).symm.trans
    (LinearMap.congr_fun (h3 _) z))

theorem exists_collaredLClass_extension (hM : IsSmoothAtlas M) (hK : IsSmoothCollar K M h)
    (i : ℕ) (L : rationalCohomology M.space (4*i)) (hL : IsSmoothHirzebruchLClass M i L) :
    ∃ LW : rationalCohomology W (4*i),
      rationalCohomologyMap (h.hom ≫ singularSubspaceIncl A) (4*i) LW=L := by
  obtain ⟨p,hp,rfl⟩ := hL
  choose P hP using fun j : Fin i => exists_collaredPontryagin_extension K M h hM hK j.val (p j) (hp j)
  refine ⟨hirzebruchClassFromPontryagin W i i P,?_⟩
  rw [hirzebruchClassFromPontryagin_pullback]
  exact congrArg (hirzebruchClassFromPontryagin M.space i i) (funext hP)

end Collar

end Novikov.PontryaginDef

namespace Novikov

open ManifoldCollar

theorem rationalHomologyMap_cap_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (p q r : ℕ) (h : p+q=r)
    (φ : rationalCohomology Y q) (z : rationalHomology X r) :
    rationalHomologyMap f p (rationalCapProduct X p q r h (rationalCohomologyMap f q φ) z)=
      rationalCapProduct Y p q r h φ (rationalHomologyMap f r z) := by
  apply rationalHomology_eq_of_pairings_eq
  intro ψ
  rw [←rationalCohomologyMap_apply,rationalCapProduct_pairing,←rationalCupProduct_pullback,
    rationalCohomologyMap_apply,←rationalCapProduct_pairing]

section Boundary

variable {W : TopCat.{0}} {A : Set W} {d : ℕ} (M : ClosedOrientedManifold.{0} d)
  (h : M.space ≅ TopCat.of A)

theorem rationalHomologyMap_collaredBoundary_fundamentalClass
    (D : CollaredFundamentalCycle (W:=W) (A:=A) d)
    (w : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of A)) (d+1))
    (hw : freeSimplicialMap (TopCat.toSSet.map h.hom) d M.fundamentalFreeCycle =
      oaiIntegralChainToRationalFree (TopCat.of A) d D.edge +
        freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of A)) d w) :
    rationalHomologyMap (h.hom ≫ singularSubspaceIncl A) d M.rationalFundamentalClass=0 := by
  let g : M.space ⟶ W := h.hom ≫ singularSubspaceIncl A
  let F := freeSimplicialComplexMap (TopCat.toSSet.map g)
  have hF : homologyMap F d (chainClass (freeSimplicialComplex (TopCat.toSSet.obj M.space)) d
      M.fundamentalFreeCycleData)=0 := by
    rw [chainClass_natural,chainClass_zero_iff_boundary]
    refine ⟨oaiIntegralChainToRationalFree W (d+1) D.chain+
      freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) (d+1) w,?_⟩
    rw [freeSimplicialComplex_d]
    change freeSimplicialBoundary (TopCat.toSSet.obj W) d
        (oaiIntegralChainToRationalFree W (d+1) D.chain+
          freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) (d+1) w)=
      freeSimplicialMap (TopCat.toSSet.map g) d M.fundamentalFreeCycle
    have hg : freeSimplicialMap (TopCat.toSSet.map g) d M.fundamentalFreeCycle=
        freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) d
          (freeSimplicialMap (TopCat.toSSet.map h.hom) d M.fundamentalFreeCycle) := by
      have he : F=freeSimplicialComplexMap (TopCat.toSSet.map h.hom)≫
          freeSimplicialComplexMap (TopCat.toSSet.map (singularSubspaceIncl A)) := by
        unfold F g
        rw [Functor.map_comp,freeSimplicialComplexMap_comp_exact]
      exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom he d) M.fundamentalFreeCycle
    have he : oaiIntegralChainToRationalFree W d
          (OAI.Topology.SingularHomology.Chains.boundary ℤ d D.chain)=
        freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) d
          (oaiIntegralChainToRationalFree (TopCat.of A) d D.edge) := by
      rw [D.edge_eq]
      exact oaiIntegralChainToRationalFree_map (singularSubspaceIncl A) d D.edge
    rw [hg,hw,map_add,map_add,oaiIntegralChainToRationalFree_boundary,he,
      freeSimplicialMap_boundary]
  have hn := ConcreteCategory.congr_hom (congrArg (fun a => homologyMap a d)
    (simpChainFreeComplexIso_natural (TopCat.toSSet.map g)))
    M.rationalFundamentalClass
  have hc {X Y Z : ChainComplex (ModuleCat.{0} ℚ) ℕ} (a : X ⟶ Y) (b : Y ⟶ Z) (x : X.homology d) :
      homologyMap (a≫b) d x=homologyMap b d (homologyMap a d x) := by
    rw [homologyMap_comp]
    rfl
  replace hn : homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj W)).hom d
      (rationalHomologyMap g d M.rationalFundamentalClass)=
    homologyMap F d (homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj M.space)).hom d
      M.rationalFundamentalClass) :=
    (hc _ _ _).symm.trans (hn.trans (hc _ _ _))
  rw [←M.fundamentalFreeCycle_class,hF] at hn
  have hi := ((homologyFunctor _ _ d).mapIso
    (simpChainFreeComplexIso (TopCat.toSSet.obj W))).toLinearEquiv.injective
  exact hi (hn.trans (map_zero ((homologyFunctor _ _ d).mapIso
    (simpChainFreeComplexIso (TopCat.toSSet.obj W))).toLinearEquiv).symm)

theorem assembledHigherSignature_eq_zero_of_null (G : Type) [Group G]
    (hG : ∀ k, Function.Bijective (regularOrbitHurewicz G k)) {X : TopCat.{0}}
    (g : M.space ⟶ X) (F : X ⟶ classifyingSpace G)
    (hnull : rationalHomologyMap g d M.rationalFundamentalClass=0)
    (L : ∀ i : ℕ, rationalCohomology M.space (4*i))
    (hL : ∀ i, 4*i≤d → ∃ LX : rationalCohomology X (4*i), rationalCohomologyMap g (4*i) LX=L i) :
    assembledHigherSignature G hG M L (g≫F)=0 := by
  have hz (p i : ℕ) (hp : p+4*i=d) :
      rationalHomologyMap (g≫F) p (geometricLHomologyComponent M L p i hp)=0 := by
    obtain ⟨LX,hLX⟩ := hL i (by omega)
    unfold geometricLHomologyComponent
    rw [rationalHomologyMap_comp,LinearMap.comp_apply,←hLX,rationalHomologyMap_cap_pullback,hnull]
    have h0 : rationalCapProduct X p (4*i) d hp LX 0=0 := by
      apply rationalHomology_eq_of_pairings_eq
      intro ψ
      rw [rationalCapProduct_pairing,map_zero,map_zero]
    rw [h0,map_zero]
  have h0 : rationalPeriodicHomologyMap (g≫F) 4 (d:ℤ) (geometricLHomologyClass M L)=0 := by
    refine DFinsupp.ext fun n => ?_
    change rationalHomologyMap (g≫F) n.val (geometricLHomologyClass M L n)=0
    unfold geometricLHomologyClass
    rw [DFinsupp.mk_apply]
    split_ifs
    · exact hz _ _ _
    · exact map_zero _
  unfold assembledHigherSignature assemblyGeometricLHomologyClass
  rw [h0,map_zero,map_zero,map_zero]

theorem assembledHigherSignature_eq_zero_of_collared
    [T2Space W] [CompactSpace W] [SecondCountableTopology W]
    [ChartedSpace (PontryaginDef.Fiber (d+1)) (↥(Aᶜ))]
    [IsManifold 𝓘(ℝ,PontryaginDef.Fiber (d+1)) ∞ (↥(Aᶜ))]
    (K : ManifoldCollar W A) (D : CollaredFundamentalCycle (W:=W) (A:=A) d)
    (hM : PontryaginDef.IsSmoothAtlas M) (hK : PontryaginDef.IsSmoothCollar K M h)
    (w : freeSimplicialChain (TopCat.toSSet.obj (TopCat.of A)) (d+1))
    (hw : freeSimplicialMap (TopCat.toSSet.map h.hom) d M.fundamentalFreeCycle =
      oaiIntegralChainToRationalFree (TopCat.of A) d D.edge +
        freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of A)) d w)
    (G : Type) [Group G] (hG : ∀ k, Function.Bijective (regularOrbitHurewicz G k))
    (F : W ⟶ classifyingSpace G)
    (L : ∀ i : ℕ, rationalCohomology M.space (4*i))
    (hL : ∀ i, 4*i≤d → PontryaginDef.IsSmoothHirzebruchLClass M i (L i)) :
    assembledHigherSignature G hG M L ((h.hom ≫ singularSubspaceIncl A) ≫ F)=0 :=
  assembledHigherSignature_eq_zero_of_null M G hG _ F
    (rationalHomologyMap_collaredBoundary_fundamentalClass M h D w hw) L
    (fun i hi => PontryaginDef.exists_collaredLClass_extension K M h hM hK i (L i) (hL i hi))

end Boundary

end Novikov
