module

public import Novikov.PontryaginGermComparison
public import Novikov.SmallChainComparison
public import Novikov.SimplicialCohomologyNaturality
public import Novikov.SingularCohomologyKunneth

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Filter Set Topology Convexity HomologicalComplex
open scoped Simplicial MonoidalCategory

namespace Novikov.PontryaginDef

variable {d : ℕ} {M : ClosedOrientedManifold.{0} d} {n m : SimplexCategory}

def tangentChartCover (M : ClosedOrientedManifold.{0} d) : TangentChartCover M := by
  let : T2Space M.space := M.hausdorff
  let : CompactSpace M.space := M.compact
  let : SecondCountableTopology M.space := M.secondCountable
  let : ChartedSpace (Fiber d) M.space := M.charts
  letI : MetricSpace M.space := TopologicalSpace.metrizableSpaceMetric M.space
  let A : M.space → Set M.space := fun x => (chartAt (Fiber d) x).source
  have hA (x : M.space) : IsOpen (A x) := (chartAt (Fiber d) x).open_source
  have hc : (Set.univ : Set M.space) ⊆ ⋃ x,A x := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x,mem_chart_source (Fiber d) x⟩
  let E := lebesgue_number_lemma_of_metric isCompact_univ hA hc
  let δ := E.choose
  have hδ : 0<δ := E.choose_spec.1
  have hr := E.choose_spec.2
  let chosen (x : M.space) := (hr x (Set.mem_univ x)).choose
  have hchosen (x : M.space) : Metric.ball x δ ⊆ A (chosen x) :=
    (hr x (Set.mem_univ x)).choose_spec
  refine ⟨fun x => Metric.ball x (δ/3),fun _ => Metric.isOpen_ball,?_,
    fun x => chartAt (Fiber d) (chosen x),?_⟩
  · intro x _
    exact Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self (by positivity)⟩
  · intro x y hx z hz
    apply hchosen x
    rw [Metric.mem_ball] at hx hz ⊢
    have h := dist_triangle z y x
    rw [dist_comm y x] at h
    linarith

def TangentChartSimplex.baseMap (p : TangentChartSimplex M n) : C(Weight n,M.space) :=
  M.space.toSSetObjEquiv (op n) p.simplex

def TangentChartSimplex.transition (p : TangentChartSimplex M n) (i j : Fin (n.len+1)) :
    OpenPartialHomeomorph (M.space × Fiber d) (M.space × Fiber d) :=
  (tangentMicrobundleCoordinates (p.charts i)).symm.trans
    (tangentMicrobundleCoordinates (p.charts j))

theorem TangentChartSimplex.transition_projection (p : TangentChartSimplex M n)
    (i j : Fin (n.len+1)) (z : M.space × Fiber d) (hz : z∈(p.transition i j).source) :
    (p.transition i j z).1=z.1 := by
  let e := tangentMicrobundleCoordinates (p.charts i)
  let f := tangentMicrobundleCoordinates (p.charts j)
  change z∈(e.symm.trans f).source at hz
  rw [OpenPartialHomeomorph.trans_source''] at hz
  obtain ⟨v,hv,rfl⟩ := hz
  change (f (e.symm (e v))).1=(e v).1
  rw [e.left_inv hv.1]
  have he : v∈(p.charts i).source ×ˢ (p.charts i).source := by
    rw [←tangentMicrobundleCoordinates_source]
    exact hv.1
  have hf : v∈(p.charts j).source ×ˢ (p.charts j).source := by
    rw [←tangentMicrobundleCoordinates_source]
    exact hv.2
  change (tangentMicrobundleCoordinates (p.charts j) v).1=(tangentMicrobundleCoordinates (p.charts i) v).1
  rw [tangentMicrobundleCoordinates_apply _ _ hf,tangentMicrobundleCoordinates_apply _ _ he]

theorem TangentChartSimplex.transition_zero (p : TangentChartSimplex M n)
    (i j : Fin (n.len+1)) (x : Weight n) :
    (p.baseMap x,0)∈(p.transition i j).source ∧ p.transition i j (p.baseMap x,0)=(p.baseMap x,0) := by
  let y := p.baseMap x
  let e := tangentMicrobundleCoordinates (p.charts i)
  let f := tangentMicrobundleCoordinates (p.charts j)
  have he : (y,y)∈e.source := by
    rw [tangentMicrobundleCoordinates_source]
    exact ⟨p.image_mem i x,p.image_mem i x⟩
  have hf : (y,y)∈f.source := by
    rw [tangentMicrobundleCoordinates_source]
    exact ⟨p.image_mem j x,p.image_mem j x⟩
  have hei : e (y,y)=(y,0) := tangentMicrobundleCoordinates_zero _ _ (p.image_mem i x)
  have hfi : f (y,y)=(y,0) := tangentMicrobundleCoordinates_zero _ _ (p.image_mem j x)
  change (y,0)∈(e.symm.trans f).source ∧ (e.symm.trans f) (y,0)=(y,0)
  constructor
  · rw [OpenPartialHomeomorph.trans_source'',←hei]
    exact ⟨(y,y),⟨he,hf⟩,rfl⟩
  · calc
      (e.symm.trans f) (y,0) = f (y,y) := by
        rw [OpenPartialHomeomorph.trans_apply,←hei,e.left_inv he]
      _ = (y,0) := hfi

def TangentChartSimplex.transitionRepresentative (p : TangentChartSimplex M n)
    (i j : Fin (n.len+1)) : GermRepresentative d n where
  coordinates := FiberGermRepresentative.pullbackCoordinates p.baseMap (p.transition i j)
    (p.transition_projection i j)
  zero_mem x := (p.transition_zero i j x).1
  zero_apply x := by
    change (x,(p.transition i j (p.baseMap x,0)).2)=(x,0)
    rw [(p.transition_zero i j x).2]
  projection_eq _ _ := rfl

def TangentChartSimplex.germBar (p : TangentChartSimplex M n) : GermBarSimplex d n :=
  p.transitionRepresentative

theorem TangentChartSimplex.transition_form (p : TangentChartSimplex M n)
    (i j : Fin (n.len+1)) (z : Weight n × Fiber d)
    (hz : z∈(p.transitionRepresentative i j).coordinates.source) :
    (p.transitionRepresentative i j).coordinates z=
      (z.1,-p.charts j (p.baseMap z.1)+
        p.charts j ((p.charts i).symm (p.charts i (p.baseMap z.1)+z.2))) := by
  have hz' : (p.baseMap z.1,z.2)∈(p.transition i j).source := hz
  have hk : (p.charts i).symm (p.charts i (p.baseMap z.1)+z.2)∈(p.charts j).source := by
    unfold transition at hz'
    rw [OpenPartialHomeomorph.trans_source] at hz'
    have h : (tangentMicrobundleCoordinates (p.charts i)).symm (p.baseMap z.1,z.2)∈
        (tangentMicrobundleCoordinates (p.charts j)).source := hz'.2
    rw [tangentMicrobundleCoordinates_source] at h
    rw [tangentMicrobundleCoordinates_symm_apply] at h
    exact h.2
  have he := tangentMicrobundleCoordinates_transition (p.charts i) (p.charts j)
    (p.baseMap z.1,z.2) (p.image_mem i z.1) (p.image_mem j z.1) hk
  change (z.1,(p.transition i j (p.baseMap z.1,z.2)).2)=_
  exact congrArg (fun v : M.space × Fiber d => (z.1,v.2)) he

theorem TangentChartSimplex.germBar_isTangent (p : TangentChartSimplex M n) :
    IsTangentGerms p p.germBar := by
  intro i j
  exact ((p.transitionRepresentative i j).existing.source_eventually).mono
    (fun z hz => p.transition_form i j z hz)

theorem TangentChartSimplex.germBar_valid (p : TangentChartSimplex M n) :
    IsGermBarSimplex p.germBar := by
  constructor
  · intro i
    filter_upwards [(p.transitionRepresentative i i).existing.source_eventually] with z hz
    have hz' : (p.baseMap z.1,z.2)∈(p.transition i i).source := hz
    let e := tangentMicrobundleCoordinates (p.charts i)
    change (p.baseMap z.1,z.2)∈(e.symm.trans e).source at hz'
    rw [OpenPartialHomeomorph.trans_source] at hz'
    have he : e (e.symm (p.baseMap z.1,z.2))=(p.baseMap z.1,z.2) := e.right_inv hz'.1
    change (z.1,(e (e.symm (p.baseMap z.1,z.2))).2)=z
    rw [he]
  · intro i j k
    let e := (p.transitionRepresentative i j).existing
    filter_upwards [e.source_eventually] with z hz
    let a := tangentMicrobundleCoordinates (p.charts i)
    let b := tangentMicrobundleCoordinates (p.charts j)
    let c := tangentMicrobundleCoordinates (p.charts k)
    let w := (p.baseMap z.1,z.2)
    have h1 : w∈(a.symm.trans b).source := hz
    have heq : (p.baseMap z.1,((a.symm.trans b) w).2)=(a.symm.trans b) w :=
      Prod.ext (p.transition_projection i j w h1).symm rfl
    rw [OpenPartialHomeomorph.trans_source] at h1
    have hb : a.symm w∈b.source := h1.2
    change (z.1,(c (a.symm w)).2)=
      (z.1,((b.symm.trans c) (p.baseMap z.1,((a.symm.trans b) w).2)).2)
    rw [heq,OpenPartialHomeomorph.trans_apply,OpenPartialHomeomorph.trans_apply,b.left_inv hb]

theorem TangentChartSimplex.germBar_unique (p : TangentChartSimplex M n)
    (g : GermBarSimplex d n) (hg : IsTangentGerms p g) :
    GermEquivalent g p.germBar := by
  intro i j
  filter_upwards [hg i j,p.germBar_isTangent i j] with z h h'
  exact h.trans h'.symm

theorem TangentChartSimplex.restrict_germBar (f : m ⟶ n) (p : TangentChartSimplex M n) :
    GermEquivalent (p.restrict f).germBar (GermBarSimplex.restrict f p.germBar) := by
  apply (GermBarSimplex.restricts_iff f p.germBar _).mp
  intro i j
  have h (i j : Fin (m.len+1)) :
      ∀ᶠ z in germNeighborhood d m,
        (p.germBar (f i) (f j)).coordinates (weightMap f z.1,z.2) =
          (weightMap f z.1,
            -p.charts (f j) (p.baseMap (weightMap f z.1))+
              p.charts (f j) ((p.charts (f i)).symm (p.charts (f i) (p.baseMap (weightMap f z.1))+z.2))) := by
    exact (FiberGermRepresentative.baseProduct_tendsto (H:=Fiber d) (weightMap f)).eventually
      (p.germBar_isTangent (f i) (f j))
  filter_upwards [h i j,(p.restrict f).germBar_isTangent i j] with z hz hz'
  rw [hz]
  rw [hz']
  rfl

theorem TangentChartCover.chartSimplex_natural (C : TangentChartCover M) (f : m ⟶ n)
    (s : C.small.obj (op n)) :
    C.chartSimplex (((C.small : SSet.{0}).map f.op) s)=(C.chartSimplex s).restrict f := by
  cases s with
  | mk s hs =>
    unfold TangentChartCover.chartSimplex TangentChartSimplex.restrict
    congr 1
    funext i
    apply congrArg C.charts
    change M.space.toSSetObjEquiv (op m) ((TopCat.toSSet.obj M.space).map f.op s)
      (StdSimplex.single i)=M.space.toSSetObjEquiv (op n) s (StdSimplex.single (f i))
    rw [TopCat.toSSetObjEquiv_naturality_apply f s]
    exact congrArg (M.space.toSSetObjEquiv (op n) s) (StdSimplex.map_single i f)

def TangentChartCover.classifying (C : TangentChartCover M) :
    (C.small : SSet.{0}) ⟶ germClassifyingSimplicialSet (Fiber d) where
  app n := TypeCat.ofHom fun s => (C.chartSimplex (n:=n.unop) s).germBar.arrows
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro s
    change (C.chartSimplex (((C.small : SSet.{0}).map f) s)).germBar.arrows=
      (germClassifyingSimplicialSet (Fiber d)).map f ((C.chartSimplex s).germBar.arrows)
    exact (congrArg (fun p : TangentChartSimplex M m.unop => p.germBar.arrows)
      (C.chartSimplex_natural f.unop s)).trans
      ((GermBarSimplex.arrows_congr ((C.chartSimplex s).restrict_germBar f.unop)).trans
        (GermBarSimplex.arrows_restrict f.unop (C.chartSimplex s).germBar_valid))

def TangentChartCover.stableClassifying (C : TangentChartCover M) :
    (C.small : SSet.{0}) ⟶ stableGermClassifyingSimplicialSet :=
  C.classifying ≫ germClassifying_toStable d

def TangentChartCover.homologyIso (C : TangentChartCover M) (q : ℕ) :
    (freeSimplicialComplex (C.small : SSet.{0})).homology q ≅ rationalHomology M.space q :=
  smallSingularSubcomplexHomologyIso C.U C.open_U C.covers q

def TangentChartCover.pullback (C : TangentChartCover M) (q : ℕ)
    (c : simplicialFreeCohomology stableGermClassifyingSimplicialSet q) : rationalCohomology M.space q :=
  (C.homologyIso q).toLinearEquiv.symm.dualMap (simplicialClassPullback C.stableClassifying q c)

theorem TangentChartCover.classifying_cocycle {q : ℕ} (C : TangentChartCover M)
    (c : StableCochain q) (hc : IsStableCocycle c) (s : (C.small : SSet.{0}) _⦋q⦌)
    (g : GermBarSimplex d ⦋q⦌) (hg : IsGermBarSimplex g)
    (ht : IsTangentGerms (C.chartSimplex s) g) :
    cochainPullback C.stableClassifying (stableCochainDesc c hc) s=c d g := by
  change stableCochainDesc c hc ((germClassifying_toStable d).app _
      (GermBarSimplex.arrows (C.chartSimplex s).germBar))=_
  calc
    _ = stableCochainDesc c hc ((germClassifying_toStable d).app _ g.arrows) :=
      congrArg (fun a : ExistingBarSimplex d ⦋q⦌ => stableCochainDesc c hc ((germClassifying_toStable d).app _ a))
        (GermBarSimplex.arrows_congr (TangentChartSimplex.germBar_unique _ _ ht)).symm
    _ = stableCochainStage c d g.arrows := stableCochainDesc_stage c hc d g.arrows
    _ = _ := stableCochainStage_arrows hc hg

theorem TangentChartCover.pullback_apply (C : TangentChartCover M) (q : ℕ)
    (c : simplicialFreeCohomology stableGermClassifyingSimplicialSet q)
    (z : (freeSimplicialComplex (C.small : SSet.{0})).homology q) :
    C.pullback q c ((C.homologyIso q).hom z)=
      c (homologyMap (freeSimplicialComplexMap C.stableClassifying) q z) := by
  unfold pullback
  change simplicialClassPullback C.stableClassifying q c
    ((C.homologyIso q).toLinearEquiv.symm ((C.homologyIso q).toLinearEquiv z))=_
  rw [LinearEquiv.symm_apply_apply,simplicialClassPullback_apply_homology]

theorem rationalCocycle_values_closed (X : TopCat.{0}) (q : ℕ) (b : rationalCocycle X q) :
    simplicialCoboundary (simplicialCochainValues (TopCat.toSSet.obj X) q b.1)=0 := by
  let S := TopCat.toSSet.obj X
  let φ : Module.Dual ℚ ((S.chainComplex rationalCoefficient).X q) := b.1
  have h := simplicialCochainValues_coboundary S q φ
  change simplicialCoboundary (simplicialCochainValues S q φ)=0
  rw [←h]
  change simplicialCochainValues S (q+1) ((rationalCochainComplex X).d q (q+1) b.1)=0
  rw [show (rationalCochainComplex X).d q (q+1) b.1=0 from LinearMap.mem_ker.mp b.2]
  rfl

theorem TangentChartCover.cocycleClass_pullback (C : TangentChartCover M) (q : ℕ)
    (b : rationalCocycle M.space q) :
    simplicialFreeCohomologyClass (cochainPullback C.small.ι
        (simplicialCochainValues (TopCat.toSSet.obj M.space) q b.1)) =
      (C.homologyIso q).toLinearEquiv.dualMap (rationalCohomologyClass M.space q b) := by
  have hc : simplicialCoboundary (simplicialCochainValues (TopCat.toSSet.obj M.space) q b.1)=0 :=
    rationalCocycle_values_closed M.space q b
  rw [←simplicialClassPullback_classes C.small.ι _ hc,
    simplicialFreeCohomologyClass_of_rationalCocycle]
  apply LinearMap.ext
  intro z
  rw [simplicialClassPullback_apply_homology]
  rfl

theorem tangentPullback_iff {q : ℕ} {c : StableCochain (q+1)} (hc : IsStableCocycle c)
    (a : rationalCohomology M.space (q+1)) :
    IsTangentPullback M q c a ↔
      ∃ C : TangentChartCover M,
        a=C.pullback (q+1) (simplicialFreeCohomologyClass (stableCochainDesc c hc)) := by
  let z := stableCochainDesc c hc
  have hz : simplicialCoboundary z=0 := stableCochainDesc_closed c hc
  constructor
  · rintro ⟨b,rfl,C,h,he⟩
    let A := cochainPullback C.small.ι (simplicialCochainValues (TopCat.toSSet.obj M.space) (q+1) b.1)
    let B := cochainPullback C.stableClassifying z
    have hab : A-B=simplicialCoboundary h := by
      funext s
      have ht := he s (C.chartSimplex s).germBar (C.chartSimplex s).germBar_valid
        (C.chartSimplex s).germBar_isTangent
      have hs : B s=c d (C.chartSimplex s).germBar :=
        C.classifying_cocycle c hc s _ (C.chartSimplex s).germBar_valid (C.chartSimplex s).germBar_isTangent
      change A s-B s=_
      rw [hs]
      exact ht
    have hclass := simplicialClass_eq_of_sub_coboundary h hab
    refine ⟨C,?_⟩
    unfold A B at hclass
    rw [C.cocycleClass_pullback,←simplicialClassPullback_classes _ z hz] at hclass
    unfold TangentChartCover.pullback
    rw [←hclass]
    apply LinearMap.ext
    intro x
    let e := (C.homologyIso (q+1)).toLinearEquiv
    change (rationalCohomologyClass M.space (q+1) b) x=
      (rationalCohomologyClass M.space (q+1) b) (e (e.symm x))
    rw [LinearEquiv.apply_symm_apply]
  · rintro ⟨C,rfl⟩
    obtain ⟨b,hb⟩ := rationalCohomologyClass_surjective M.space (q+1)
      (C.pullback (q+1) (simplicialFreeCohomologyClass z))
    let A := cochainPullback C.small.ι (simplicialCochainValues (TopCat.toSSet.obj M.space) (q+1) b.1)
    let B := cochainPullback C.stableClassifying z
    have ha : simplicialCoboundary A=0 := cochainPullback_cocycle _ _ (rationalCocycle_values_closed _ _ b)
    have hb' : simplicialCoboundary B=0 := cochainPullback_cocycle _ _ hz
    have hab : simplicialFreeCohomologyClass A=simplicialFreeCohomologyClass B := by
      unfold A B
      rw [C.cocycleClass_pullback,hb,←simplicialClassPullback_classes _ z hz]
      unfold TangentChartCover.pullback
      apply LinearMap.ext
      intro x
      let e := (C.homologyIso (q+1)).toLinearEquiv
      let y := simplicialClassPullback C.stableClassifying (q+1) (simplicialFreeCohomologyClass z)
      change y (e.symm (e x))=y x
      rw [LinearEquiv.symm_apply_apply]
    obtain ⟨h,he⟩ := exists_coboundary_of_equal_simplicialClass A B ha hb' hab
    refine ⟨b,hb,C,h,?_⟩
    intro s g hg ht
    have hs := congrFun he s
    change A s-B s=simplicialCoboundary h s at hs
    have ht' : B s=c d g := C.classifying_cocycle c hc s g hg ht
    rw [ht'] at hs
    exact hs

theorem TangentChartSimplex.extensionality (p p' : TangentChartSimplex M n)
    (h : p.simplex=p'.simplex) (hc : p.charts=p'.charts) : p=p' := by
  cases p
  cases p'
  cases h
  cases hc
  rfl

def tangentChartNerve (M : ClosedOrientedManifold.{0} d) : SSet.{0} where
  obj n := TangentChartSimplex M n.unop
  map f := TypeCat.ofHom (TangentChartSimplex.restrict f.unop)
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro p
    apply TangentChartSimplex.extensionality
    · change (TopCat.toSSet.obj M.space).map (𝟙 n) p.simplex=p.simplex
      exact ConcreteCategory.congr_hom ((TopCat.toSSet.obj M.space).map_id n) p.simplex
    · rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    apply TangentChartSimplex.extensionality
    · change (TopCat.toSSet.obj M.space).map (f≫g) p.simplex=
        (TopCat.toSSet.obj M.space).map g ((TopCat.toSSet.obj M.space).map f p.simplex)
      rw [Functor.map_comp]
      rfl
    · rfl

def tangentChartNerve_forget (M : ClosedOrientedManifold.{0} d) :
    tangentChartNerve M ⟶ TopCat.toSSet.obj M.space where
  app _ := TypeCat.ofHom TangentChartSimplex.simplex
  naturality _ _ _ := rfl

def tangentChartNerve_classifying (M : ClosedOrientedManifold.{0} d) :
    tangentChartNerve M ⟶ germClassifyingSimplicialSet (Fiber d) where
  app _ := TypeCat.ofHom fun p => p.germBar.arrows
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro p
    change (p.restrict f.unop).germBar.arrows=
      (germClassifyingSimplicialSet (Fiber d)).map f p.germBar.arrows
    exact (GermBarSimplex.arrows_congr (TangentChartSimplex.restrict_germBar f.unop p)).trans
      (GermBarSimplex.arrows_restrict f.unop p.germBar_valid)

def TangentChartCover.sectionMap (C : TangentChartCover M) : (C.small : SSet.{0}) ⟶ tangentChartNerve M where
  app n := TypeCat.ofHom (C.chartSimplex (n:=n.unop))
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro s
    exact C.chartSimplex_natural f.unop s

theorem TangentChartCover.sectionMap_forget (C : TangentChartCover M) :
    C.sectionMap ≫ tangentChartNerve_forget M=C.small.ι := rfl

theorem TangentChartCover.sectionMap_classifying (C : TangentChartCover M) :
    C.sectionMap ≫ tangentChartNerve_classifying M=C.classifying := rfl

def TangentChartSimplex.mix (p p' : TangentChartSimplex M n)
    (h : p.simplex=p'.simplex) (t : Fin (n.len+1) → Fin 2) : TangentChartSimplex M n where
  simplex := p.simplex
  charts i := if t i=0 then p.charts i else p'.charts i
  image_mem i x := by
    split_ifs
    · exact p.image_mem i x
    · rw [h]
      exact p'.image_mem i x

theorem tangentChartNerve_sameSimplex {S : SSet.{0}} (f g : S ⟶ tangentChartNerve M)
    (h : f≫tangentChartNerve_forget M=g≫tangentChartNerve_forget M)
    (n : SimplexCategoryᵒᵖ) (z : S.obj n) : (f.app n z).simplex=(g.app n z).simplex := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app h n) z
  exact he

def tangentChartNerve_mix {S : SSet.{0}} (f g : S ⟶ tangentChartNerve M)
    (h : f≫tangentChartNerve_forget M=g≫tangentChartNerve_forget M) :
    S ⊗ Δ[1] ⟶ tangentChartNerve M where
  app n := TypeCat.ofHom fun z =>
    TangentChartSimplex.mix (f.app n z.1) (g.app n z.1)
      (tangentChartNerve_sameSimplex f g h n z.1)
      (SSet.stdSimplex.asOrderHom z.2)
  naturality n m a := by
    apply ConcreteCategory.hom_ext
    intro z
    have hf : f.app m (S.map a z.1)=(f.app n z.1).restrict a.unop :=
      ConcreteCategory.congr_hom (f.naturality a) z.1
    have hg : g.app m (S.map a z.1)=(g.app n z.1).restrict a.unop :=
      ConcreteCategory.congr_hom (g.naturality a) z.1
    change TangentChartSimplex.mix (f.app m (S.map a z.1)) (g.app m (S.map a z.1))
      (tangentChartNerve_sameSimplex f g h m (S.map a z.1))
      (SSet.stdSimplex.asOrderHom ((SSet.stdSimplex.obj ⦋1⦌).map a z.2)) =
      (TangentChartSimplex.mix (f.app n z.1) (g.app n z.1)
        (tangentChartNerve_sameSimplex f g h n z.1) (SSet.stdSimplex.asOrderHom z.2)).restrict a.unop
    apply TangentChartSimplex.extensionality
    · change (f.app m (S.map a z.1)).simplex=(TopCat.toSSet.obj M.space).map a (f.app n z.1).simplex
      exact congrArg (fun p : TangentChartSimplex M m.unop => p.simplex) hf
    · funext i
      change (if SSet.stdSimplex.asOrderHom z.2 (a.unop i)=0 then
        (f.app m (S.map a z.1)).charts i else (g.app m (S.map a z.1)).charts i) =
        (if SSet.stdSimplex.asOrderHom z.2 (a.unop i)=0 then (f.app n z.1).charts (a.unop i)
          else (g.app n z.1).charts (a.unop i))
      rw [hf,hg]
      rfl

def tangentChartNerve_homotopy {S : SSet.{0}} (f g : S ⟶ tangentChartNerve M)
    (h : f≫tangentChartNerve_forget M=g≫tangentChartNerve_forget M) :
    SSet.Homotopy f g where
  h := tangentChartNerve_mix f g h
  h₀ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply TangentChartSimplex.extensionality
    · rfl
    · funext i
      change (if (0 : Fin 2)=0 then (f.app n x).charts i else (g.app n x).charts i)=(f.app n x).charts i
      rw [ite_eq_left rfl]
  h₁ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply TangentChartSimplex.extensionality
    · exact tangentChartNerve_sameSimplex f g h n x
    · funext i
      change (if (1 : Fin 2)=0 then (f.app n x).charts i else (g.app n x).charts i)=(g.app n x).charts i
      rw [ite_eq_right (by decide)]
  rel := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact x.1.property.elim

theorem TangentChartCover.pullback_independent (C D : TangentChartCover M) (q : ℕ)
    (c : simplicialFreeCohomology stableGermClassifyingSimplicialSet q) :
    C.pullback q c=D.pullback q c := by
  let U : M.space × M.space → Set M.space := fun x => C.U x.1 ∩ D.U x.2
  have hU (i : M.space × M.space) : IsOpen (U i) := (C.open_U _).inter (D.open_U _)
  have hcU : (Set.univ : Set M.space) ⊆ ⋃ i,U i := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (C.covers hx)
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (D.covers hx)
    exact Set.mem_iUnion.mpr ⟨(i,j),hi,hj⟩
  let R := smallSingularSubcomplex M.space U
  have hC : R ≤ C.small := by
    intro n s hs
    obtain ⟨i,hi⟩ := hs
    exact ⟨i.1,hi.trans inter_subset_left⟩
  have hD : R ≤ D.small := by
    intro n s hs
    obtain ⟨i,hi⟩ := hs
    exact ⟨i.2,hi.trans inter_subset_right⟩
  let iC : (R : SSet.{0}) ⟶ C.small := SSet.Subcomplex.homOfLE hC
  let iD : (R : SSet.{0}) ⟶ D.small := SSet.Subcomplex.homOfLE hD
  let e := smallSingularSubcomplexHomologyIso U hU hcU q
  let f := iC ≫ C.sectionMap
  let g := iD ≫ D.sectionMap
  have h : f≫tangentChartNerve_forget M=g≫tangentChartNerve_forget M := by
    change (iC ≫ C.sectionMap) ≫ tangentChartNerve_forget M=
      (iD ≫ D.sectionMap) ≫ tangentChartNerve_forget M
    rw [Category.assoc,Category.assoc,C.sectionMap_forget,D.sectionMap_forget]
    exact (SSet.Subcomplex.homOfLE_ι hC).trans (SSet.Subcomplex.homOfLE_ι hD).symm
  have hmap := freeSimplicialHomologyMap_homotopy (tangentChartNerve_homotopy f g h) q
  let t : tangentChartNerve M ⟶ stableGermClassifyingSimplicialSet :=
    tangentChartNerve_classifying M ≫ germClassifying_toStable d
  have hcomp {T V W : SSet.{0}} (a : T ⟶ V) (b : V ⟶ W) :
      homologyMap (freeSimplicialComplexMap (a≫b)) q =
        homologyMap (freeSimplicialComplexMap a) q ≫ homologyMap (freeSimplicialComplexMap b) q := by
    rw [freeSimplicialComplexMap_comp_exact,homologyMap_comp]
  have heC : homologyMap (freeSimplicialComplexMap iC) q ≫ (C.homologyIso q).hom=e.hom :=
    smallSingularSubcomplexHomologyIso_natural C.U U C.open_U C.covers hU hcU hC q
  have heD : homologyMap (freeSimplicialComplexMap iD) q ≫ (D.homologyIso q).hom=e.hom :=
    smallSingularSubcomplexHomologyIso_natural D.U U D.open_U D.covers hU hcU hD q
  apply LinearMap.ext
  intro z
  obtain ⟨w,rfl⟩ := e.toLinearEquiv.surjective z
  change C.pullback q c (e.hom w)=D.pullback q c (e.hom w)
  have hCw : (C.homologyIso q).hom (homologyMap (freeSimplicialComplexMap iC) q w)=e.hom w :=
    ConcreteCategory.congr_hom heC w
  have hDw : (D.homologyIso q).hom (homologyMap (freeSimplicialComplexMap iD) q w)=e.hom w :=
    ConcreteCategory.congr_hom heD w
  calc
    C.pullback q c (e.hom w) = c (homologyMap (freeSimplicialComplexMap (iC≫C.stableClassifying)) q w) := by
      rw [←hCw,C.pullback_apply,hcomp]
      rfl
    _ = c (homologyMap (freeSimplicialComplexMap (iD≫D.stableClassifying)) q w) := ?_
    _ = D.pullback q c (e.hom w) := by
      rw [←hDw,D.pullback_apply,hcomp]
      rfl
  have hf : iC ≫ C.stableClassifying=f≫t := by
    unfold f t TangentChartCover.stableClassifying
    rw [←C.sectionMap_classifying,Category.assoc,Category.assoc]
  have hg : iD ≫ D.stableClassifying=g≫t := by
    unfold g t TangentChartCover.stableClassifying
    rw [←D.sectionMap_classifying,Category.assoc,Category.assoc]
  rw [hf,hg,hcomp f t,hcomp g t,hmap]

def simplicialUnliftZero (S : SSet.{0}) : SSet.uliftFunctor.{0,0}.obj S ⟶ S where
  app _ := TypeCat.ofHom ULift.down
  naturality _ _ _ := rfl

def diagonalTangentTrivialization {X : Type} [TopologicalSpace X] {r : ℕ}
    (b : TopologicalMicrobundle X (X × X) (Fiber r))
    (hs : ∀ x, b.sectionMap x=(x,x)) (hp : ∀ z, b.projection z=z.1)
    (e : OpenPartialHomeomorph X (Fiber r)) (he : e.target=Set.univ) : b.Trivialization where
  base := e.source
  open_base := e.open_source
  coordinates := tangentMicrobundleCoordinates e
  target_eq := by
    rw [tangentMicrobundleCoordinates_target,he]
    rfl
  projection_eq z hz := by
    rw [tangentMicrobundleCoordinates_source] at hz
    rw [hp,tangentMicrobundleCoordinates_apply e z hz]
  section_mem x hx := by
    rw [hs,tangentMicrobundleCoordinates_source]
    exact ⟨hx,hx⟩
  section_eq x hx := by
    rw [hs]
    exact tangentMicrobundleCoordinates_zero e x hx

private theorem trivialization_ext {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    {r : ℕ} {b : TopologicalMicrobundle X E (Fiber r)} (s t : b.Trivialization)
    (h : s.base=t.base) (hc : s.coordinates=t.coordinates) : s=t := by
  cases s
  cases t
  cases h
  cases hc
  rfl

theorem diagonalTangentTrivialization_pullback {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {r : ℕ}
    (b : TopologicalMicrobundle X (X × X) (Fiber r)) (b' : TopologicalMicrobundle Y (Y × Y) (Fiber r))
    (hs : ∀ x, b.sectionMap x=(x,x)) (hp : ∀ z, b.projection z=z.1)
    (hs' : ∀ y, b'.sectionMap y=(y,y)) (hp' : ∀ z, b'.projection z=z.1)
    (f : Y ≃ₜ X) (c : OpenPartialHomeomorph X (Fiber r)) (hc : c.target=Set.univ) :
    (diagonalTangentTrivialization b hs hp c hc).pullback
      ⟨f,f.prodCongr f,fun y => (congrArg (f.prodCongr f) (hs' y)).trans (hs (f y)).symm,
        fun z => (hp (f.prodCongr f z)).trans (congrArg f (hp' z)).symm⟩ =
    diagonalTangentTrivialization b' hs' hp' (f.transOpenPartialHomeomorph c) hc := by
  apply trivialization_ext
  · rfl
  · apply OpenPartialHomeomorph.ext
    · intro z
      rfl
    · intro z
      rfl
    · change (f.prodCongr f) ⁻¹' (tangentMicrobundleCoordinates c).source =
        (tangentMicrobundleCoordinates (f.transOpenPartialHomeomorph c)).source
      rw [tangentMicrobundleCoordinates_source,tangentMicrobundleCoordinates_source]
      rfl

section FullTangentCharts

variable (M) (metric : MetricSpace M.space) (htop : M.space.str=metric.toUniformSpace.toTopologicalSpace)

variable (e : M.space → OpenPartialHomeomorph M.space (Fiber d))
variable (r : ℝ) (hr : 0<r) (hb : letI : MetricSpace M.space := metric.replaceTopology htop
  ∀ x, Metric.ball x (3*r) ⊆ (e x).source)

def fullTangentChartCover : TangentChartCover M := by
  letI : MetricSpace M.space := metric.replaceTopology htop
  exact {
    U x := Metric.ball x r
    open_U _ := Metric.isOpen_ball
    covers x _ := Set.mem_iUnion.mpr ⟨x,Metric.mem_ball_self hr⟩
    charts := e
    chart_contains x y hx z hz := by
      apply hb x
      rw [Metric.mem_ball] at hx hz ⊢
      have ht := dist_triangle z y x
      rw [dist_comm y x] at ht
      linarith }

def fullTangentMicrobundleCover (he : ∀ x, (e x).target=Set.univ) :
    letI : MetricSpace M.space := metric.replaceTopology htop
    MicrobundleMetricCover M.topologicalTangentMicrobundle := by
  letI : MetricSpace M.space := metric.replaceTopology htop
  exact ⟨r,hr,fun x => diagonalTangentTrivialization M.topologicalTangentMicrobundle
    (fun _ => rfl) (fun _ => rfl) (e x) (he x),hb⟩

theorem fullTangentChartCover_classifying (he : ∀ x, (e x).target=Set.univ) :
    letI : MetricSpace M.space := metric.replaceTopology htop
    (fullTangentChartCover M metric htop e r hr hb).stableClassifying =
      (fullTangentMicrobundleCover M metric htop e r hr hb he).stableClassifying M.topologicalTangentMicrobundle ≫
        simplicialUnliftZero stableGermClassifyingSimplicialSet := by
  let : MetricSpace M.space := metric.replaceTopology htop
  let C := fullTangentChartCover M metric htop e r hr hb
  let D := fullTangentMicrobundleCover M metric htop e r hr hb he
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  intro s
  let p : TangentChartSimplex M m.unop := C.chartSimplex (n:=m.unop) s
  let q := D.chartSimplex M.topologicalTangentMicrobundle (n:=m) s
  let F := germClassifying_toStable d
  change F.app m p.germBar.arrows=F.app m q.germArrows
  apply congrArg (fun a : ExistingBarSimplex d m.unop => F.app m a)
  refine ComposableArrows.ext (F:=p.germBar.arrows) (G:=q.germArrows) (fun _ => rfl) ?_
  intro i hi
  let f : (⟨i,by omega⟩ : Fin (m.unop.len+1)) ⟶ ⟨i+1,by omega⟩ :=
    homOfLE (Fin.mk_le_mk.mpr (Nat.le_succ i))
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  change p.germBar.arrows.map f=q.germArrows.map f
  exact GermBarSimplex.arrows_map p.germBar_valid f

end FullTangentCharts

theorem tangentPullback_iff_eq {q : ℕ} {c : StableCochain (q+1)} (hc : IsStableCocycle c)
    (a : rationalCohomology M.space (q+1)) :
    IsTangentPullback M q c a ↔
      a=(tangentChartCover M).pullback (q+1) (simplicialFreeCohomologyClass (stableCochainDesc c hc)) := by
  rw [tangentPullback_iff hc]
  constructor
  · rintro ⟨C,h⟩
    exact h.trans (C.pullback_independent _ _ _)
  · exact fun h => ⟨tangentChartCover M,h⟩

theorem isRationalPontryagin_iff_eq_of_stableClass {i : ℕ}
    (c : StableCochain (4*(i+1))) (hc : IsStableCocycle c) (hn : NormalizedPontryagin i c)
    (hu : ∀ (c' : StableCochain (4*(i+1))) (hc' : IsStableCocycle c'),
      NormalizedPontryagin i c' →
      simplicialFreeCohomologyClass (stableCochainDesc c' hc') =
        simplicialFreeCohomologyClass (stableCochainDesc c hc))
    (a : rationalCohomology M.space (4*(i+1))) :
    IsRationalPontryagin M i a ↔
      a=(tangentChartCover M).pullback (4*(i+1)) (simplicialFreeCohomologyClass (stableCochainDesc c hc)) := by
  constructor
  · rintro ⟨c',hc',hn',ha⟩
    have hp := (tangentPullback_iff_eq (q:=4*(i+1)-1) hc' a).mp ha
    rw [hu c' hc' hn'] at hp
    exact hp
  · intro ha
    refine ⟨c,hc,hn,?_⟩
    exact (tangentPullback_iff_eq (q:=4*(i+1)-1) hc a).mpr ha

theorem isRationalPontryagin_existsUnique_of_stableClass (M : ClosedOrientedManifold.{0} d) (i : ℕ)
    (c : StableCochain (4*(i+1))) (hc : IsStableCocycle c) (hn : NormalizedPontryagin i c)
    (hu : ∀ (c' : StableCochain (4*(i+1))) (hc' : IsStableCocycle c'),
      NormalizedPontryagin i c' →
      simplicialFreeCohomologyClass (stableCochainDesc c' hc') =
        simplicialFreeCohomologyClass (stableCochainDesc c hc)) :
    ∃! a, IsRationalPontryagin M i a := by
  exact ⟨_,(isRationalPontryagin_iff_eq_of_stableClass c hc hn hu _).mpr rfl,
    fun _ ha => (isRationalPontryagin_iff_eq_of_stableClass c hc hn hu _).mp ha⟩

end Novikov.PontryaginDef
