module

public import Novikov.ClassifyingFiniteTrivialization
public import Novikov.BarycentricNeighborhoodExtension
public import Novikov.FiniteOrderRealization
public import Novikov.TupleRealizationJoin

@[expose] public section

noncomputable section

open CategoryTheory Convexity Filter Opposite Set Topology
open scoped Classical Simplicial unitInterval

namespace Novikov.FiniteClassifyingTrivialization

universe u

variable {G : Type u} [Group G] {X : TopCat.{u}} {f : X ⟶ classifyingSpace G}
    (A : FiniteClassifyingTrivialization f)

theorem orderComplexRealization_eq : A.orderComplexRealization = orderChainWeightSpace A.Face := by
  ext z
  exact ⟨fun h => h.2,fun h => ⟨z.support_weights_nonempty,h⟩⟩

def orderComplexNerveHomeomorph [CompactSpace X] : A.orderComplexRealization ≃ₜ RealizationModel (nerve A.Face) :=
  (Homeomorph.setCongr A.orderComplexRealization_eq).trans (orderNerveWeightsHomeomorph A.Face).symm

def orderGroupNerveMap {P : Type u} [PartialOrder P] (F : P ⥤ SingleObj G) : nerve P ⟶ groupNerve G where
  app _ := TypeCat.ofHom (fun a => a ⋙ F)
  naturality _ _ _ := by ext; rfl

def orderComplexClassifyingMap [CompactSpace X] :
    TopCat.of A.orderComplexRealization ⟶ classifyingSpace G :=
  TopCat.ofHom ⟨A.orderComplexNerveHomeomorph,A.orderComplexNerveHomeomorph.continuous⟩ ≫
    realizationFromModel (nerve A.Face) ≫ SSet.toTop.map (orderGroupNerveMap A.faceClassifyingFunctor)

theorem orderComplexRealizationMap_extend [CompactSpace X] {Y : Type*} [TopologicalSpace Y] [NormalSpace Y]
    (e : C(X,Y)) (he : IsClosedEmbedding e) : ∃ W : Set Y, IsOpen W ∧ ∃ hw : ∀ x, e x ∈ W,
      ∃ F : C(W,A.orderComplexRealization), ∀ x, F ⟨e x,hw x⟩ = A.orderComplexRealizationMap x := by
  let r := Homeomorph.setCongr A.orderComplexRealization_eq
  let f : C(X,orderChainWeightSpace A.Face) := ⟨fun x => r (A.orderComplexRealizationMap x),
    r.continuous.comp A.orderComplexRealizationMap.continuous⟩
  obtain ⟨W,hW,hw,F,hF⟩ := orderChainWeightSpace_extend_of_closedEmbedding e he f
  refine ⟨W,hW,hw,⟨fun w => r.symm (F w),r.symm.continuous.comp F.continuous⟩,?_⟩
  intro x
  exact (congrArg r.symm (hF x)).trans (r.symm_apply_apply (A.orderComplexRealizationMap x))

theorem faceClassifyingFunctor_map_transition {a b : A.Face} (r : a ⟶ b)
    {x : X} (i : A.index) (hi : x ∈ A.domain i)
    (h : ∀ j : b.indices, x ∈ A.domain j.val)
    (he : ∀ j k : b.indices, b.edge j k = A.transition j.val k.val (h j) (h k)) :
    A.faceClassifyingFunctor.map r =
      A.transition i b.baseIndex.val hi (h b.baseIndex) *
        (A.transition i a.baseIndex.val hi (h (Face.includeIndex (leOfHom r) a.baseIndex)))⁻¹ := by
  let j := Face.includeIndex (leOfHom r) a.baseIndex
  let k := b.baseIndex
  change b.edge j k = A.transition i k.val hi (h k) * (A.transition i j.val hi (h j))⁻¹
  rw [he j k,← A.transition_comp i j.val k.val hi (h j) (h k),mul_assoc,mul_inv_cancel,mul_one]

def nerveTupleLabels {P : Type u} [PartialOrder P] (label : P → G) : nerve P ⟶ tupleSimplicial G where
  app _ := TypeCat.ofHom (fun a => label ∘ a.obj)
  naturality _ _ _ := by ext; rfl

def Face.supportedAt (a : A.Face) (x : X) : Prop :=
  ∃ h : ∀ i : a.indices, x ∈ tsupport (A.partition i.val),
    ∀ i j : a.indices, a.edge i j = A.transition i.val j.val (A.subordinate i.val (h i)) (A.subordinate j.val (h j))

abbrev SupportedFace (x : X) := {a : A.Face // Face.supportedAt A a x}

def supportedFaceInclusion (x : X) : A.SupportedFace x ⥤ A.Face :=
  (show Monotone (Subtype.val : A.SupportedFace x → A.Face) from fun _ _ h => h).functor

def supportedFaceLabel (x : X) (i : A.index) (hi : x ∈ A.domain i) (a : A.SupportedFace x) : G :=
  A.transition i a.val.baseIndex.val hi
    (A.subordinate a.val.baseIndex.val (a.property.choose a.val.baseIndex))

theorem supportedFaceLabel_map (x : X) (i : A.index) (hi : x ∈ A.domain i)
    {a b : A.SupportedFace x} (r : a ⟶ b) :
    (A.supportedFaceInclusion x ⋙ A.faceClassifyingFunctor).map r =
      A.supportedFaceLabel x i hi b * (A.supportedFaceLabel x i hi a)⁻¹ :=
  A.faceClassifyingFunctor_map_transition ((A.supportedFaceInclusion x).map r) i hi
    (fun j => A.subordinate j.val (b.property.choose j)) b.property.choose_spec

theorem supportedFaceNerve_projection (x : X) (i : A.index) (hi : x ∈ A.domain i) :
    nerveTupleLabels (A.supportedFaceLabel x i hi) ≫ tupleToGroupNerve G =
      orderGroupNerveMap (A.supportedFaceInclusion x ⋙ A.faceClassifyingFunctor) := by
  ext n : 1
  apply ConcreteCategory.hom_ext
  intro a
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro j hj
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  exact (A.supportedFaceLabel_map x i hi (a.map' j (j + 1))).symm

abbrev ActiveIndex (x : X) := {i : A.index // x ∈ tsupport (A.partition i)}

structure LabelNeighborhood (x : X) where
  domain : Set X
  isOpen_domain : IsOpen domain
  point_mem : x ∈ domain
  support_mono : ∀ y ∈ domain, ∀ i : A.index, y ∈ tsupport (A.partition i) → x ∈ tsupport (A.partition i)
  chart_mem : ∀ (y : domain) (i : A.ActiveIndex x), y.val ∈ A.domain i.val
  transition_eq : ∀ (y : domain) (i j : A.ActiveIndex x),
    A.transition i.val j.val (chart_mem y i) (chart_mem y j) =
      A.transition i.val j.val (A.subordinate i.val i.property) (A.subordinate j.val j.property)

theorem exists_labelNeighborhood (x : X) : Nonempty (A.LabelNeighborhood x) := by
  let : Finite A.index := A.finite
  let U : Set X := ⋂ i : A.ActiveIndex x, A.domain i.val
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i => A.domain_open i.val)
  have hx : x ∈ U := mem_iInter.mpr (fun i => A.subordinate i.val i.property)
  let u (y : U) (i : A.ActiveIndex x) : y.val ∈ A.domain i.val := mem_iInter.mp y.property i
  let label (i j : A.ActiveIndex x) (y : U) := A.transition i.val j.val (u y i) (u y j)
  have hlabel (i j : A.ActiveIndex x) : IsLocallyConstant (label i j) :=
    (A.transition_locallyConstant i.val j.val).comp_continuous
      (continuous_subtype_val.subtype_mk (fun y => ⟨u y i,u y j⟩))
  let xu : U := ⟨x,hx⟩
  have he : ∀ᶠ y in 𝓝 xu, ∀ i j, label i j y = label i j xu :=
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => (hlabel i j).eventually_eq xu))
  rw [nhds_subtype,eventually_comap] at he
  have hsupport : ∀ᶠ y in 𝓝 x, ∀ i : A.index, y ∈ tsupport (A.partition i) → x ∈ tsupport (A.partition i) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : x ∈ tsupport (A.partition i)
    · exact Eventually.of_forall (fun _ _ => hi)
    · filter_upwards [(isClosed_tsupport (A.partition i)).isOpen_compl.mem_nhds hi] with y hy
      exact fun h => (hy h).elim
  have hav : ∀ᶠ y in 𝓝 x, (∀ i : A.index, y ∈ tsupport (A.partition i) → x ∈ tsupport (A.partition i)) ∧
      ∃ h : y ∈ U, ∀ i j, label i j ⟨y,h⟩ = label i j xu := by
    filter_upwards [hsupport,hU.mem_nhds hx,he] with y hy hyU hyEq
    exact ⟨hy,hyU,hyEq ⟨y,hyU⟩ rfl⟩
  obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp hav
  exact ⟨{
    domain := V
    isOpen_domain := hVo
    point_mem := hxV
    support_mono := fun y hy => (hV hy).1
    chart_mem := fun y i => u ⟨y.val,(hV y.property).2.choose⟩ i
    transition_eq := fun y => (hV y.property).2.choose_spec }⟩

theorem LabelNeighborhood.supportedFace_of_weight {x : X} (V : A.LabelNeighborhood x) [Fintype A.index]
    (y : V.domain) (a : A.Face) (ha : 0 < a.weight y.val) : Face.supportedAt A a x := by
  obtain ⟨⟨h,he⟩,hw⟩ := (a.weight_pos_iff y.val).mp ha
  have hy (i : a.indices) : y.val ∈ tsupport (A.partition i.val) := subset_closure
    (((A.supportWeight_pos_iff a.indices y.val).mp hw).1 i.val i.property).ne'
  let i0 (i : a.indices) : A.ActiveIndex x := ⟨i.val,V.support_mono y.val y.property i.val (hy i)⟩
  exact ⟨fun i => (i0 i).property,fun i j => (he i j).trans (V.transition_eq y (i0 i) (i0 j))⟩

theorem LabelNeighborhood.exists_nerveFactor [CompactSpace X] {x : X} (V : A.LabelNeighborhood x) :
    ∃ g : C(V.domain,RealizationModel (nerve (A.SupportedFace x))), ∀ y : V.domain,
      realizationModelMap (nerveMap (A.supportedFaceInclusion x)) (g y) =
        A.orderComplexNerveHomeomorph (A.orderComplexRealizationMap y.val) := by
  let : Finite A.index := A.finite
  let : Fintype A.index := Fintype.ofFinite A.index
  let S : Set A.Face := {a | Face.supportedAt A a x}
  let e := Homeomorph.setCongr A.orderComplexRealization_eq
  let z : C(V.domain,orderChainWeightSpace A.Face) := ⟨fun y => e (A.orderComplexRealizationMap y.val),
    e.continuous.comp (A.orderComplexRealizationMap.continuous.comp continuous_subtype_val)⟩
  obtain ⟨g,hg⟩ := orderChainWeightSpace_restrict A.Face S z (fun y a ha =>
    LabelNeighborhood.supportedFace_of_weight A V y a ((A.orderComplexRealizationMap_support_iff y.val a).mp ha))
  let H := orderNerveWeightsHomeomorph (A.SupportedFace x)
  let q : C(V.domain,RealizationModel (nerve (A.SupportedFace x))) :=
    ⟨fun y => H.symm (g y),H.symm.continuous.comp g.continuous⟩
  refine ⟨q,fun y => orderNerveWeights_injective A.Face (Subtype.ext ?_)⟩
  rw [orderNerveWeights_map]
  have hl : orderNerveWeights (A.SupportedFace x) (q y) = g y := H.apply_symm_apply (g y)
  have hr : orderNerveWeights A.Face (A.orderComplexNerveHomeomorph (A.orderComplexRealizationMap y.val)) = z y :=
    (orderNerveWeightsHomeomorph A.Face).apply_symm_apply (z y)
  rw [hl,hr]
  exact hg y

theorem realizationModelMap_comp_apply {S T U : SSet.{u}} (f : S ⟶ T) (g : T ⟶ U) (z : RealizationModel S) :
    realizationModelMap g (realizationModelMap f z) = realizationModelMap (f ≫ g) z := by
  obtain ⟨r,rfl⟩ := Quot.mk_surjective z
  rfl

theorem orderGroupNerveMap_comp {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    (J : P ⥤ Q) (F : Q ⥤ SingleObj G) :
    nerveMap J ≫ orderGroupNerveMap F = orderGroupNerveMap (J ⋙ F) := by
  ext n : 2
  rfl

theorem LabelNeighborhood.localLift_projects [CompactSpace X] {x : X} (V : A.LabelNeighborhood x)
    (i : A.ActiveIndex x) (q : C(V.domain,RealizationModel (nerve (A.SupportedFace x))))
    (hq : ∀ y : V.domain, realizationModelMap (nerveMap (A.supportedFaceInclusion x)) (q y) =
      A.orderComplexNerveHomeomorph (A.orderComplexRealizationMap y.val)) (y : V.domain) :
    universalGroupProjection G (realizationModelMap
      (nerveTupleLabels (A.supportedFaceLabel x i.val (A.subordinate i.val i.property))) (q y)) =
      classifyingModelMap (TopCat.ofHom A.orderComplexRealizationMap ≫ A.orderComplexClassifyingMap) y.val := by
  let L := nerveTupleLabels (A.supportedFaceLabel x i.val (A.subordinate i.val i.property))
  change realizationModelMap (tupleToGroupNerve G) (realizationModelMap L (q y)) = _
  rw [realizationModelMap_comp_apply,A.supportedFaceNerve_projection,← orderGroupNerveMap_comp,
    ← realizationModelMap_comp_apply,hq y]
  let F := orderGroupNerveMap A.faceClassifyingFunctor
  let z := A.orderComplexNerveHomeomorph (A.orderComplexRealizationMap y.val)
  change realizationModelMap F z = realizationToModel (groupNerve G)
    (SSet.toTop.map F (realizationFromModel (nerve A.Face) z))
  rw [← realizationModel_naturality]
  exact (ConcreteCategory.congr_hom (realizationToModel_fromModel (groupNerve G)) _).symm

structure LocalPolyhedralLift [CompactSpace X] where
  center : X
  neighborhood : A.LabelNeighborhood center
  anchor : A.ActiveIndex center
  factor : C(neighborhood.domain,RealizationModel (nerve (A.SupportedFace center)))
  factor_eq : ∀ y : neighborhood.domain,
    realizationModelMap (nerveMap (A.supportedFaceInclusion center)) (factor y) =
      A.orderComplexNerveHomeomorph (A.orderComplexRealizationMap y.val)

theorem exists_localPolyhedralLift [CompactSpace X] (x : X) :
    ∃ L : A.LocalPolyhedralLift, L.center = x := by
  obtain ⟨V⟩ := A.exists_labelNeighborhood x
  obtain ⟨i,hi⟩ := A.partition.exists_pos (mem_univ x)
  obtain ⟨g,hg⟩ := LabelNeighborhood.exists_nerveFactor A V
  exact ⟨⟨x,V,⟨i,subset_closure hi.ne'⟩,g,hg⟩,rfl⟩

variable {A}

def LocalPolyhedralLift.source [CompactSpace X] (L : A.LocalPolyhedralLift) :
    C(L.neighborhood.domain,ClassifyingCover f) :=
  (A.sectionMap L.anchor.val).comp (ContinuousMap.inclusion (fun _ h => L.neighborhood.chart_mem ⟨_,h⟩ L.anchor))

def LocalPolyhedralLift.target [CompactSpace X] (L : A.LocalPolyhedralLift) :
    C(L.neighborhood.domain,UniversalGroupSpace G) :=
  let φ := nerveTupleLabels (A.supportedFaceLabel L.center L.anchor.val (A.subordinate _ L.anchor.property))
  ⟨fun y => realizationModelMap φ (L.factor y),(realizationModelMap_continuous φ).comp L.factor.continuous⟩

theorem LocalPolyhedralLift.target_representation [CompactSpace X] (L : A.LocalPolyhedralLift)
    (y : L.neighborhood.domain) (a : (nerve A.Face).N) (t : SimplexWeight ⦋a.dim⦌)
    (ht : ∀ i, t.weights i ≠ 0)
    (ha : realizationModelMk (nerve A.Face) ⦋a.dim⦌ a.simplex t =
      A.orderComplexNerveHomeomorph (A.orderComplexRealizationMap y.val)) :
    ∃ (h : ∀ j : Fin (a.dim+1), y.val ∈ A.domain (a.simplex.obj j).baseIndex.val),
      L.target y = realizationModelMk (tupleSimplicial G) ⦋a.dim⦌
        (fun j => A.transition L.anchor.val (a.simplex.obj j).baseIndex.val
          (L.neighborhood.chart_mem y L.anchor) (h j)) t := by
  let : Finite A.index := A.finite
  let : Fintype A.index := Fintype.ofFinite A.index
  have hweight : t.map a.simplex.obj = (A.orderComplexRealizationMap y.val).val := by
    have hgood := congrArg (fun z => (orderNerveWeights A.Face z).val) ha
    rw [orderNerveWeights_mk] at hgood
    exact hgood.trans (congrArg Subtype.val ((orderNerveWeightsHomeomorph A.Face).apply_symm_apply _))
  have hpos (j : Fin (a.dim+1)) : 0 < (a.simplex.obj j).weight y.val := by
    apply (A.orderComplexRealizationMap_support_iff y.val (a.simplex.obj j)).mp
    rw [← hweight]
    apply Finsupp.mem_support_iff.mpr
    simpa only [StdSimplex.weights_map,Finsupp.mapDomain_apply_of_injective
      ((PartialOrder.mem_nerve_nonDegenerate_iff_injective _).mp a.nonDegenerate)] using ht j
  let b (j : Fin (a.dim+1)) : A.SupportedFace L.center :=
    ⟨a.simplex.obj j,LabelNeighborhood.supportedFace_of_weight A L.neighborhood y _ (hpos j)⟩
  have hb : Monotone b := fun _ _ h => a.simplex.monotone h
  let bσ : (nerve (A.SupportedFace L.center)).obj (op ⦋a.dim⦌) := hb.functor
  have hbσ : (nerveMap (A.supportedFaceInclusion L.center)).app _ bσ = a.simplex := by
    apply ComposableArrows.ext (fun _ => rfl)
    intro j hj
    exact Subsingleton.elim _ _
  have he : L.factor y = realizationModelMk _ ⦋a.dim⦌ bσ t := by
    apply orderNerveMap_injective _ (A.supportedFaceInclusion L.center) Subtype.val_injective
    rw [realizationModelMap_mk,hbσ,L.factor_eq y,ha]
  let i0 (j : Fin (a.dim+1)) : A.ActiveIndex L.center :=
    ⟨(a.simplex.obj j).baseIndex.val,(b j).property.choose (a.simplex.obj j).baseIndex⟩
  refine ⟨fun j => L.neighborhood.chart_mem y (i0 j),?_⟩
  change realizationModelMap (nerveTupleLabels
    (A.supportedFaceLabel L.center L.anchor.val (A.subordinate _ L.anchor.property))) (L.factor y) = _
  rw [he]
  change realizationModelMk (tupleSimplicial G) ⦋a.dim⦌ (fun j =>
    A.supportedFaceLabel L.center L.anchor.val (A.subordinate _ L.anchor.property) (b j)) t = _
  apply congrArg (fun v => realizationModelMk (tupleSimplicial G) ⦋a.dim⦌ v t)
  funext j
  exact (L.neighborhood.transition_eq y L.anchor (i0 j)).symm

theorem LocalPolyhedralLift.overlap [CompactSpace X] (L M : A.LocalPolyhedralLift) (x : X)
    (hL : x ∈ L.neighborhood.domain) (hM : x ∈ M.neighborhood.domain) :
    ∃ g : G, classifyingCoverTranslate f g (L.source ⟨x,hL⟩) = M.source ⟨x,hM⟩ ∧
      g • L.target ⟨x,hL⟩ = M.target ⟨x,hM⟩ := by
  let h₁ := L.neighborhood.chart_mem ⟨x,hL⟩ L.anchor
  let h₂ := M.neighborhood.chart_mem ⟨x,hM⟩ M.anchor
  let g := A.transition L.anchor.val M.anchor.val h₁ h₂
  refine ⟨g,A.transition_translate L.anchor.val M.anchor.val h₁ h₂,?_⟩
  obtain ⟨a,t,ht,ha⟩ := orderNerve_positive_representation A.Face
    (A.orderComplexNerveHomeomorph (A.orderComplexRealizationMap x))
  obtain ⟨kL,hkL⟩ := L.target_representation ⟨x,hL⟩ a t ht ha
  obtain ⟨kM,hkM⟩ := M.target_representation ⟨x,hM⟩ a t ht ha
  rw [hkL,hkM]
  change realizationModelMk (tupleSimplicial G) ⦋a.dim⦌ (fun j =>
    A.transition L.anchor.val (a.simplex.obj j).baseIndex.val h₁ (kL j) * g⁻¹) t = _
  apply congrArg (fun v => realizationModelMk (tupleSimplicial G) ⦋a.dim⦌ v t)
  funext j
  let k := (a.simplex.obj j).baseIndex.val
  change A.transition L.anchor.val k h₁ (kL j) * g⁻¹ = A.transition M.anchor.val k h₂ (kM j)
  have hc := A.transition_comp L.anchor.val M.anchor.val k h₁ h₂ (kM j)
  rw [← hc,mul_assoc,mul_inv_cancel,mul_one]

def LocalPolyhedralLift.path [CompactSpace X] (L : A.LocalPolyhedralLift) :
    C(unitInterval × L.neighborhood.domain,RealizationModel (groupNerve G)) := by
  let P : Type u := A.SupportedFace L.center
  let φ : nerve P ⟶ tupleSimplicial G :=
    nerveTupleLabels (A.supportedFaceLabel L.center L.anchor.val (A.subordinate _ L.anchor.property))
  let Z : Type u := unitInterval × L.neighborhood.domain
  let E : Type u := UniversalGroupSpace G × (unitInterval × RealizationModel (nerve P))
  let src : C(Z,UniversalGroupSpace G) := (classifyingCoverSecond f).hom.comp (L.source.comp ContinuousMap.snd)
  let arg : C(Z,unitInterval × RealizationModel (nerve P)) := ContinuousMap.fst.prodMk (L.factor.comp ContinuousMap.snd)
  let j : C(E,UniversalGroupSpace G) := ⟨fun p => tupleJoin p.2.1 p.1 (realizationModelMap φ p.2.2),
    tupleJoin_continuous_finiteOrderNerve (A := G) (P := P) φ⟩
  let π : C(UniversalGroupSpace G,RealizationModel (groupNerve G)) :=
    ⟨universalGroupProjection G,realizationModelMap_continuous (tupleToGroupNerve G)⟩
  exact π.comp (j.comp (src.prodMk arg))

theorem LocalPolyhedralLift.path_overlap [CompactSpace X] (L M : A.LocalPolyhedralLift) (r : unitInterval)
    (x : X) (hL : x ∈ L.neighborhood.domain) (hM : x ∈ M.neighborhood.domain) :
    L.path (r,⟨x,hL⟩) = M.path (r,⟨x,hM⟩) := by
  obtain ⟨g,hsource,htarget⟩ := L.overlap M x hL hM
  have hs := congrArg (fun z : ClassifyingCover f => z.val.2) hsource
  change g • (L.source ⟨x,hL⟩).val.2 = (M.source ⟨x,hM⟩).val.2 at hs
  change universalGroupProjection G (tupleJoin r (L.source ⟨x,hL⟩).val.2 (L.target ⟨x,hL⟩)) =
    universalGroupProjection G (tupleJoin r (M.source ⟨x,hM⟩).val.2 (M.target ⟨x,hM⟩))
  rw [← hs,← htarget,← tupleJoin_smul,universalGroupProjection_smul]

theorem LocalPolyhedralLift.path_zero [CompactSpace X] (L : A.LocalPolyhedralLift) (y : L.neighborhood.domain) :
    L.path (0,y) = classifyingModelMap f y.val := by
  change universalGroupProjection G (tupleJoin 0 (L.source y).val.2 (L.target y)) = _
  rw [tupleJoin_zero]
  exact (L.source y).property.symm.trans (congrArg (classifyingModelMap f)
    (A.sectionMap_proj L.anchor.val ⟨y.val,L.neighborhood.chart_mem y L.anchor⟩))

theorem LocalPolyhedralLift.path_one [CompactSpace X] (L : A.LocalPolyhedralLift) (y : L.neighborhood.domain) :
    L.path (1,y) = classifyingModelMap
      (TopCat.ofHom A.orderComplexRealizationMap ≫ A.orderComplexClassifyingMap) y.val := by
  change universalGroupProjection G (tupleJoin 1 (L.source y).val.2 (L.target y)) = _
  rw [tupleJoin_one]
  exact LabelNeighborhood.localLift_projects A L.neighborhood L.anchor L.factor L.factor_eq y

def orderComplexClassifyingHomotopy (A : FiniteClassifyingTrivialization f) [CompactSpace X] :
    ContinuousMap.Homotopy f.hom
      (TopCat.ofHom A.orderComplexRealizationMap ≫ A.orderComplexClassifyingMap).hom := by
  let L (x : X) := (A.exists_localPolyhedralLift x).choose
  have hL (x : X) : x ∈ (L x).neighborhood.domain := by
    have h : (L x).center = x := (A.exists_localPolyhedralLift x).choose_spec
    exact Eq.mp (congrArg (fun y : X => y ∈ (L x).neighborhood.domain) h) (L x).neighborhood.point_mem
  let H (p : unitInterval × X) := (L p.2).path (p.1,⟨p.2,hL p.2⟩)
  have hc : Continuous H := by
    apply continuous_iff_continuousAt.mpr
    intro p
    let V := L p.2
    let U : Set (unitInterval × X) := Prod.snd ⁻¹' V.neighborhood.domain
    have hU : IsOpen U := V.neighborhood.isOpen_domain.preimage continuous_snd
    have hp : p ∈ U := hL p.2
    have hc : ContinuousOn H U := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      let r (q : U) : unitInterval × V.neighborhood.domain := (q.val.1,⟨q.val.2,q.property⟩)
      have hr : Continuous r := (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun q => q.property))
      have he : U.domRestrict H = V.path ∘ r := funext fun q =>
        (L q.val.2).path_overlap V q.val.1 q.val.2 (hL q.val.2) q.property
      rw [he]
      exact V.path.continuous.comp hr
    exact (hc p hp).continuousAt (hU.mem_nhds hp)
  refine ⟨⟨fun p => realizationFromModel (groupNerve G) (H p),
    (realizationFromModel (groupNerve G)).hom.continuous.comp hc⟩,?_,?_⟩
  · intro x
    change realizationFromModel (groupNerve G) ((L x).path (0,⟨x,hL x⟩)) = f x
    rw [(L x).path_zero]
    exact ConcreteCategory.congr_hom (realizationFromModel_toModel (groupNerve G)) (f x)
  · intro x
    let f' := TopCat.ofHom A.orderComplexRealizationMap ≫ A.orderComplexClassifyingMap
    change realizationFromModel (groupNerve G) ((L x).path (1,⟨x,hL x⟩)) = f' x
    rw [(L x).path_one]
    exact ConcreteCategory.congr_hom (realizationFromModel_toModel (groupNerve G)) (f' x)

theorem exists_finitePolyhedralClassifyingHomotopy (f : X ⟶ classifyingSpace G) [CompactSpace X] [T2Space X] :
    ∃ A : FiniteClassifyingTrivialization f, Nonempty (ContinuousMap.Homotopy f.hom
      (TopCat.ofHom A.orderComplexRealizationMap ≫ A.orderComplexClassifyingMap).hom) := by
  obtain ⟨A⟩ := exists_finiteClassifyingTrivialization f
  exact ⟨A,⟨A.orderComplexClassifyingHomotopy⟩⟩

end Novikov.FiniteClassifyingTrivialization
