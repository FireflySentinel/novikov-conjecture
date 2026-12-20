module

public import Mathlib.Topology.PartitionOfUnity
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Novikov.CoverCompactAction

@[expose] public section

noncomputable section

open CategoryTheory Convexity Filter Set Topology
open scoped BigOperators Classical

namespace Novikov

universe u

variable {G : Type u} [Group G] {X : TopCat.{u}} (f : X ⟶ classifyingSpace G)

structure FiniteClassifyingTrivialization where
  index : Type u
  finite : Finite index
  domain : index → Set X
  domain_open : ∀ i, IsOpen (domain i)
  sectionMap : ∀ i, C(domain i,ClassifyingCover f)
  sectionMap_proj : ∀ i (x : domain i), classifyingCoverFirst f (sectionMap i x) = x.val
  partition : PartitionOfUnity index X
  subordinate : partition.IsSubordinate domain

theorem classifyingCover_exists_localSection (x : X) : ∃ U : Set X, x ∈ U ∧ IsOpen U ∧
    ∃ s : C(U,ClassifyingCover f), ∀ y : U, classifyingCoverFirst f (s y) = y.val := by
  obtain ⟨_,U,hx,hopen,_,H,hH⟩ := classifyingCover_isCoveringMap f x
  obtain ⟨e,he⟩ := (universalGroupProjection_quotientMap G).surjective (classifyingModelMap f x)
  let z : (classifyingCoverFirst f) ⁻¹' {x} := ⟨⟨(x,e),he.symm⟩,rfl⟩
  let lift : C(U,ClassifyingCover f) := ⟨fun y => (H.symm (y,z)).val,
    continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))⟩
  refine ⟨U,hx,hopen,lift,?_⟩
  intro y
  exact (hH (H.symm (y,z))).symm.trans (congrArg (fun p => p.1.val) (H.apply_symm_apply (y,z)))

theorem exists_finiteClassifyingTrivialization [T2Space X] [CompactSpace X] :
    Nonempty (FiniteClassifyingTrivialization f) := by
  classical
  choose U hU hUopen lift hlift using classifyingCover_exists_localSection f
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U hUopen (fun x _ => mem_iUnion.mpr ⟨x,hU x⟩)
  let V (i : t) := U i.val
  have hV : (univ : Set X) ⊆ ⋃ i : t, V i := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hi,hix⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hix⟩
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate_of_locallyFinite isClosed_univ V
    (fun i => hUopen i.val) (locallyFinite_of_finite V) hV
  exact ⟨⟨t,inferInstance,V,fun i => hUopen i.val,fun i => lift i.val,fun i => hlift i.val,ρ,hρ⟩⟩

variable {f} (A : FiniteClassifyingTrivialization f)

theorem classifyingCover_existsUnique_translate (a b : ClassifyingCover f)
    (h : classifyingCoverFirst f a = classifyingCoverFirst f b) :
    ∃! g : G, classifyingCoverTranslate f g a = b := by
  have hf : universalGroupProjection G b.val.2 = universalGroupProjection G a.val.2 :=
    b.property.symm.trans ((congrArg (classifyingModelMap f) h.symm).trans a.property)
  obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp ((universalGroupProjection_fiber _ _).mp hf)
  refine ⟨g,Subtype.ext (Prod.ext h hg),?_⟩
  intro k hk
  let : IsCancelSMul G (UniversalGroupSpace G) := (universalGroupProjection_isQuotientCoveringMap G).isCancelSMul
  exact IsCancelSMul.right_cancel' k g a.val.2 ((congrArg (fun z : ClassifyingCover f => z.val.2) hk).trans hg.symm)

def FiniteClassifyingTrivialization.transition (i j : A.index) {x : X}
    (hi : x ∈ A.domain i) (hj : x ∈ A.domain j) : G :=
  (classifyingCover_existsUnique_translate (A.sectionMap i ⟨x,hi⟩) (A.sectionMap j ⟨x,hj⟩)
    ((A.sectionMap_proj i ⟨x,hi⟩).trans (A.sectionMap_proj j ⟨x,hj⟩).symm)).exists.choose

theorem FiniteClassifyingTrivialization.transition_translate (i j : A.index) {x : X}
    (hi : x ∈ A.domain i) (hj : x ∈ A.domain j) :
    classifyingCoverTranslate f (A.transition i j hi hj) (A.sectionMap i ⟨x,hi⟩) = A.sectionMap j ⟨x,hj⟩ :=
  (classifyingCover_existsUnique_translate (A.sectionMap i ⟨x,hi⟩) (A.sectionMap j ⟨x,hj⟩)
    ((A.sectionMap_proj i ⟨x,hi⟩).trans (A.sectionMap_proj j ⟨x,hj⟩).symm)).exists.choose_spec

theorem FiniteClassifyingTrivialization.transition_eq (i j : A.index) {x : X}
    (hi : x ∈ A.domain i) (hj : x ∈ A.domain j) (g : G)
    (hg : classifyingCoverTranslate f g (A.sectionMap i ⟨x,hi⟩) = A.sectionMap j ⟨x,hj⟩) :
    A.transition i j hi hj = g := by
  obtain ⟨a,_,ha⟩ := classifyingCover_existsUnique_translate (A.sectionMap i ⟨x,hi⟩) (A.sectionMap j ⟨x,hj⟩)
    ((A.sectionMap_proj i ⟨x,hi⟩).trans (A.sectionMap_proj j ⟨x,hj⟩).symm)
  exact (ha _ (A.transition_translate i j hi hj)).trans (ha g hg).symm

theorem FiniteClassifyingTrivialization.transition_self (i : A.index) {x : X} (hi : x ∈ A.domain i) :
    A.transition i i hi hi = 1 := A.transition_eq i i hi hi 1 (by simp)

theorem FiniteClassifyingTrivialization.transition_comp (i j k : A.index) {x : X}
    (hi : x ∈ A.domain i) (hj : x ∈ A.domain j) (hk : x ∈ A.domain k) :
    A.transition j k hj hk * A.transition i j hi hj = A.transition i k hi hk := by
  symm
  apply A.transition_eq i k hi hk
  rw [classifyingCoverTranslate_mul, ContinuousMap.comp_apply, A.transition_translate i j, A.transition_translate j k]

theorem FiniteClassifyingTrivialization.transition_locallyConstant (i j : A.index) :
    IsLocallyConstant (fun x : {x : X // x ∈ A.domain i ∩ A.domain j} =>
      A.transition i j x.property.1 x.property.2) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  let g := A.transition i j x.property.1 x.property.2
  let Y : Set X := A.domain i ∩ A.domain j
  let a : C(Y,ClassifyingCover f) := (classifyingCoverTranslate f g).comp
    ((A.sectionMap i).comp (ContinuousMap.inclusion Set.inter_subset_left))
  let b : C(Y,ClassifyingCover f) := (A.sectionMap j).comp (ContinuousMap.inclusion Set.inter_subset_right)
  let a' : C(Y,UniversalGroupSpace G) := (classifyingCoverSecond f).hom.comp a
  let b' : C(Y,UniversalGroupSpace G) := (classifyingCoverSecond f).hom.comp b
  have h : a x = b x := A.transition_translate i j x.property.1 x.property.2
  have h' : a' x = b' x := congrArg (classifyingCoverSecond f).hom h
  obtain ⟨U,hU,hsep⟩ := universalGroupProjection_disjoint (b' x)
  have ha : ∀ᶠ y in 𝓝 x, a' y ∈ U := a'.continuous.continuousAt (h'.symm ▸ hU)
  have hb : ∀ᶠ y in 𝓝 x, b' y ∈ U := b'.continuous.continuousAt hU
  filter_upwards [ha,hb] with y hay hby
  have haz : classifyingCoverFirst f (a y) = y.val := A.sectionMap_proj i ⟨y.val,y.property.1⟩
  have hbz : classifyingCoverFirst f (b y) = y.val := A.sectionMap_proj j ⟨y.val,y.property.2⟩
  have hbproj : universalGroupProjection G (b' y) = universalGroupProjection G (a' y) :=
    (b y).property.symm.trans ((congrArg (classifyingModelMap f) (hbz.trans haz.symm)).trans (a y).property)
  obtain ⟨k,hk⟩ := MulAction.mem_orbit_iff.mp ((universalGroupProjection_fiber _ _).mp hbproj)
  have hk₁ := hsep k ⟨b' y,⟨a' y,hay,hk⟩,hby⟩
  rw [hk₁,one_smul] at hk
  exact A.transition_eq i j y.property.1 y.property.2 g
    (Subtype.ext (Prod.ext (haz.trans hbz.symm) hk))

def FiniteClassifyingTrivialization.transitionSet (i j : A.index) : Set G :=
  {g | ∃ (x : X) (hi : x ∈ tsupport (A.partition i)) (hj : x ∈ tsupport (A.partition j)),
    classifyingCoverTranslate f g (A.sectionMap i ⟨x,A.subordinate i hi⟩) =
      A.sectionMap j ⟨x,A.subordinate j hj⟩}

theorem FiniteClassifyingTrivialization.transitionSet_finite [CompactSpace X] (i j : A.index) :
    (A.transitionSet i j).Finite := by
  let sectionOnSupport (k : A.index) : C(tsupport (A.partition k),ClassifyingCover f) :=
    (A.sectionMap k).comp (ContinuousMap.inclusion (A.subordinate k))
  let K (k : A.index) := range (sectionOnSupport k)
  have hK (k : A.index) : IsCompact (K k) := by
    let : CompactSpace (tsupport (A.partition k)) :=
      isCompact_iff_compactSpace.mp (isClosed_tsupport (A.partition k)).isCompact
    exact isCompact_range (sectionOnSupport k).continuous
  apply (classifyingCoverTranslate_inter_finite f (K i) (K j) (hK i) (hK j)).subset
  rintro g ⟨x,hi,hj,he⟩
  refine ⟨sectionOnSupport i ⟨x,hi⟩,⟨⟨x,hi⟩,rfl⟩,?_⟩
  exact ⟨⟨x,hj⟩,he.symm⟩

namespace FiniteClassifyingTrivialization

abbrev FaceData := Σ s : Finset A.index, (i j : s) → A.transitionSet i.val j.val

def FaceRealized (a : A.FaceData) : Prop :=
  a.1.Nonempty ∧ ∃ (x : X) (h : ∀ i : a.1, x ∈ tsupport (A.partition i.val)),
    ∀ i j : a.1, (a.2 i j).val = A.transition i.val j.val (A.subordinate i.val (h i)) (A.subordinate j.val (h j))

abbrev Face := {a : A.FaceData // A.FaceRealized a}

instance [CompactSpace X] : Finite A.Face := by
  let : Finite A.index := A.finite
  let : Fintype A.index := Fintype.ofFinite A.index
  let : ∀ i j : A.index, Finite (A.transitionSet i j) := fun i j => Finite.to_subtype (A.transitionSet_finite i j)
  exact Finite.of_injective (fun a : A.Face => a.val) Subtype.val_injective

def faceOfSupport (x : X) (s : Finset A.index) (hs : s.Nonempty)
    (h : ∀ i : s, x ∈ tsupport (A.partition i.val)) : A.Face :=
  ⟨⟨s,fun i j => ⟨A.transition i.val j.val (A.subordinate i.val (h i)) (A.subordinate j.val (h j)),
      ⟨x,h i,h j,A.transition_translate i.val j.val (A.subordinate i.val (h i)) (A.subordinate j.val (h j))⟩⟩⟩,
    hs,x,h,fun _ _ => rfl⟩

variable {A}

def Face.indices (a : A.Face) : Finset A.index := a.val.1

def Face.edge (a : A.Face) (i j : a.indices) : G := (a.val.2 i j).val

theorem Face.edge_self (a : A.Face) (i : a.indices) : a.edge i i = 1 := by
  obtain ⟨_,x,h,he⟩ := a.property
  change (a.val.2 i i).val = 1
  rw [he i i]
  exact A.transition_self i.val (A.subordinate i.val (h i))

theorem Face.edge_comp (a : A.Face) (i j k : a.indices) : a.edge j k * a.edge i j = a.edge i k := by
  obtain ⟨_,x,h,he⟩ := a.property
  change (a.val.2 j k).val * (a.val.2 i j).val = (a.val.2 i k).val
  rw [he j k,he i j,he i k]
  exact A.transition_comp i.val j.val k.val (A.subordinate i.val (h i)) (A.subordinate j.val (h j))
    (A.subordinate k.val (h k))

def Face.IsSubface (a b : A.Face) : Prop :=
  ∃ h : a.indices ⊆ b.indices, ∀ i j : a.indices,
    a.edge i j = b.edge ⟨i.val,h i.property⟩ ⟨j.val,h j.property⟩

instance : PartialOrder A.Face where
  le := Face.IsSubface
  le_refl a := ⟨fun _ h => h,fun _ _ => rfl⟩
  le_trans a b c hab hbc := by
    obtain ⟨hab,heab⟩ := hab
    obtain ⟨hbc,hebc⟩ := hbc
    exact ⟨hab.trans hbc,fun i j => (heab i j).trans (hebc ⟨i.val,hab i.property⟩ ⟨j.val,hab j.property⟩)⟩
  le_antisymm a b hab hba := by
    obtain ⟨hs,h⟩ := hab
    obtain ⟨ht,_⟩ := hba
    obtain ⟨⟨s,p⟩,hp⟩ := a
    obtain ⟨⟨t,q⟩,hq⟩ := b
    change s ⊆ t at hs
    change t ⊆ s at ht
    have he := Finset.Subset.antisymm hs ht
    subst t
    apply Subtype.ext
    apply congrArg (Sigma.mk s)
    funext i j
    exact Subtype.ext (h i j)

def Face.includeIndex {a b : A.Face} (h : a ≤ b) (i : a.indices) : b.indices :=
  ⟨i.val,(show a.IsSubface b from h).choose i.property⟩

theorem Face.edge_includeIndex {a b : A.Face} (h : a ≤ b) (i j : a.indices) :
    b.edge (Face.includeIndex h i) (Face.includeIndex h j) = a.edge i j :=
  ((show a.IsSubface b from h).choose_spec i j).symm

def Face.baseIndex (a : A.Face) : a.indices := ⟨a.property.1.choose,a.property.1.choose_spec⟩

def faceClassifyingFunctor (A : FiniteClassifyingTrivialization f) : A.Face ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map {a b} h := b.edge (Face.includeIndex (leOfHom h) a.baseIndex) b.baseIndex
  map_id a := a.edge_self a.baseIndex
  map_comp {a b c} h k := by
    let i := Face.includeIndex (leOfHom h) a.baseIndex
    let j := Face.includeIndex (leOfHom k) b.baseIndex
    let i' := Face.includeIndex (leOfHom k) i
    change c.edge i' c.baseIndex = c.edge j c.baseIndex * b.edge i b.baseIndex
    rw [← Face.edge_includeIndex (leOfHom k) i b.baseIndex]
    exact (c.edge_comp i' j c.baseIndex).symm

def orderComplex (A : FiniteClassifyingTrivialization f) : PreAbstractSimplicialComplex A.Face where
  faces := {s | s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1,?_⟩
    intro t hts ht
    exact ⟨ht,fun a ha b hb => hs.2 a (hts ha) b (hts hb)⟩

theorem faceOfSupport_mono (A : FiniteClassifyingTrivialization f) (x : X) {s t : Finset A.index}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
    (hx : ∀ i : t, x ∈ tsupport (A.partition i.val)) :
    A.faceOfSupport x s hs (fun i => hx ⟨i.val,h i.property⟩) ≤ A.faceOfSupport x t ht hx := by
  exact ⟨h,fun _ _ => rfl⟩

def orderComplexRealization (A : FiniteClassifyingTrivialization f) : Set (StdSimplex ℝ A.Face) :=
  {z | z.weights.support ∈ A.orderComplex}

section Weights

variable (A : FiniteClassifyingTrivialization f) [Fintype A.index]

def supportWeight (s : Finset A.index) (x : X) : ℝ :=
  (∏ i ∈ s, A.partition i x) *
    (∏ i ∈ s, ∏ j ∈ Finset.univ \ s, max (A.partition i x - A.partition j x) 0)

theorem supportWeight_continuous (s : Finset A.index) : Continuous (A.supportWeight s) := by
  apply Continuous.mul
  · exact continuous_finsetProd _ (fun i _ => (A.partition i).continuous)
  · exact continuous_finsetProd _ (fun i _ => continuous_finsetProd _ (fun j _ =>
      ((A.partition i).continuous.sub (A.partition j).continuous).max continuous_const))

theorem supportWeight_nonneg (s : Finset A.index) (x : X) : 0 ≤ A.supportWeight s x :=
  mul_nonneg (Finset.prod_nonneg (fun i _ => A.partition.nonneg i x))
    (Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => le_max_right ..)))

theorem supportWeight_pos_iff (s : Finset A.index) (x : X) : 0 < A.supportWeight s x ↔
    (∀ i ∈ s, 0 < A.partition i x) ∧ (∀ i ∈ s, ∀ j ∉ s, A.partition j x < A.partition i x) := by
  have realPos (r : ℝ) (h : 0 ≤ r) : 0 < r ↔ r ≠ 0 := ⟨ne_of_gt,fun e => lt_of_le_of_ne h e.symm⟩
  rw [realPos _ (A.supportWeight_nonneg s x),supportWeight,mul_ne_zero_iff]
  simp only [Finset.prod_ne_zero_iff,Finset.mem_sdiff,Finset.mem_univ,true_and]
  simp only [← realPos _ (A.partition.nonneg _ x),← realPos _ (le_max_right ..),lt_max_iff,lt_irrefl,
    or_false,sub_pos]

theorem supportWeight_pos_comparable (x : X) (s t : Finset A.index)
    (hs : 0 < A.supportWeight s x) (ht : 0 < A.supportWeight t x) : s ⊆ t ∨ t ⊆ s := by
  by_contra! h
  obtain ⟨i,his,hit⟩ := Finset.not_subset.mp h.1
  obtain ⟨j,hjt,hjs⟩ := Finset.not_subset.mp h.2
  exact not_lt_of_gt (((A.supportWeight_pos_iff s x).mp hs).2 i his j hjs)
    (((A.supportWeight_pos_iff t x).mp ht).2 j hjt i hit)

variable {A}

def Face.matchesAt (a : A.Face) (x : X) : Prop :=
  ∃ h : ∀ i : a.indices, x ∈ A.domain i.val,
    ∀ i j : a.indices, a.edge i j = A.transition i.val j.val (h i) (h j)

def Face.weight (a : A.Face) (x : X) : ℝ :=
  if a.matchesAt x then A.supportWeight a.indices x else 0

theorem Face.weight_nonneg (a : A.Face) (x : X) : 0 ≤ a.weight x := by
  unfold Face.weight
  split
  · exact A.supportWeight_nonneg a.indices x
  · exact le_rfl

theorem Face.weight_le (a : A.Face) (x : X) : a.weight x ≤ A.supportWeight a.indices x := by
  unfold Face.weight
  split
  · exact le_rfl
  · exact A.supportWeight_nonneg a.indices x

theorem Face.weight_pos_iff (a : A.Face) (x : X) : 0 < a.weight x ↔
    a.matchesAt x ∧ 0 < A.supportWeight a.indices x := by
  by_cases h : a.matchesAt x <;> simp [Face.weight,h]

theorem Face.weight_continuous (a : A.Face) : Continuous a.weight := by
  let U : Set X := ⋂ i : a.indices, A.domain i.val
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i => A.domain_open i.val)
  let dom (y : U) (i : a.indices) : y.val ∈ A.domain i.val := mem_iInter.mp y.property i
  let label (i j : a.indices) (y : U) := A.transition i.val j.val (dom y i) (dom y j)
  have hlabel (i j : a.indices) : IsLocallyConstant (label i j) :=
    (A.transition_locallyConstant i.val j.val).comp_continuous
      (continuous_subtype_val.subtype_mk (fun y => ⟨dom y i,dom y j⟩))
  have hm (y : U) : a.matchesAt y.val ↔ ∀ i j, a.edge i j = label i j y :=
    ⟨fun ⟨_,h⟩ => h,fun h => ⟨dom y,h⟩⟩
  have hcont : ContinuousOn a.weight U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply continuous_iff_continuousAt.mpr
    intro y
    have he : ∀ᶠ z in 𝓝 y, ∀ i j, label i j z = label i j y :=
      eventually_all.mpr (fun i => eventually_all.mpr (fun j => (hlabel i j).eventually_eq y))
    have he' : ∀ᶠ z in 𝓝 y, a.matchesAt z.val ↔ a.matchesAt y.val := by
      filter_upwards [he] with z hz
      simp only [hm,hz]
    by_cases hy : a.matchesAt y.val
    · apply ((A.supportWeight_continuous a.indices).comp continuous_subtype_val).continuousAt.congr
      filter_upwards [he'] with z hz
      exact (ite_eq_left (hz.mpr hy)).symm
    · apply continuousAt_const.congr
      filter_upwards [he'] with z hz
      exact (ite_eq_right (fun h => hy (hz.mp h))).symm
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : A.supportWeight a.indices x = 0
  · have hw : a.weight x = 0 := le_antisymm ((a.weight_le x).trans_eq hx) (a.weight_nonneg x)
    unfold ContinuousAt
    rw [hw]
    have hl : Tendsto (A.supportWeight a.indices) (𝓝 x) (𝓝 0) := by
      rw [← hx]
      exact (A.supportWeight_continuous a.indices).continuousAt
    exact squeeze_zero a.weight_nonneg a.weight_le hl
  · have hp := lt_of_le_of_ne (A.supportWeight_nonneg a.indices x) (Ne.symm hx)
    have hxU : x ∈ U := mem_iInter.mpr (fun i => A.subordinate i.val
      (subset_closure (((A.supportWeight_pos_iff a.indices x).mp hp).1 i.val i.property).ne'))
    exact (hcont x hxU).continuousAt (hU.mem_nhds hxU)

theorem Face.weight_pos_comparable (a b : A.Face) (x : X) (ha : 0 < a.weight x) (hb : 0 < b.weight x) :
    a ≤ b ∨ b ≤ a := by
  obtain ⟨⟨ha,hea⟩,hwa⟩ := (a.weight_pos_iff x).mp ha
  obtain ⟨⟨hb,heb⟩,hwb⟩ := (b.weight_pos_iff x).mp hb
  rcases A.supportWeight_pos_comparable x a.indices b.indices hwa hwb with h | h
  · exact Or.inl ⟨h,fun i j => (hea i j).trans (heb ⟨i.val,h i.property⟩ ⟨j.val,h j.property⟩).symm⟩
  · exact Or.inr ⟨h,fun i j => (heb i j).trans (hea ⟨i.val,h i.property⟩ ⟨j.val,h j.property⟩).symm⟩

theorem exists_pos_face_weight (A : FiniteClassifyingTrivialization f) [Fintype A.index] (x : X) :
    ∃ a : A.Face, 0 < a.weight x := by
  let s := A.partition.finsupport x
  have hne (i : A.index) : i ∈ s ↔ A.partition i x ≠ 0 := A.partition.mem_finsupport x
  obtain ⟨i,hi⟩ := A.partition.exists_pos (mem_univ x)
  have hs : s.Nonempty := ⟨i,(hne i).mpr hi.ne'⟩
  have hx (j : s) : x ∈ tsupport (A.partition j.val) := subset_closure ((hne j.val).mp j.property)
  let a := A.faceOfSupport x s hs hx
  refine ⟨a,(a.weight_pos_iff x).mpr ⟨⟨fun j => A.subordinate j.val (hx j),fun _ _ => rfl⟩,?_⟩⟩
  apply (A.supportWeight_pos_iff s x).mpr
  have hp (j : A.index) (hj : j ∈ s) : 0 < A.partition j x :=
    lt_of_le_of_ne (A.partition.nonneg j x) ((hne j).mp hj).symm
  refine ⟨hp,fun j hj k hk => ?_⟩
  have hk' : A.partition k x = 0 := not_ne_iff.mp (fun h => hk ((hne k).mpr h))
  rw [hk']
  exact hp j hj

end Weights

def orderComplexRealizationMap (A : FiniteClassifyingTrivialization f) [CompactSpace X] :
    C(X,A.orderComplexRealization) := by
  let : Finite A.index := A.finite
  let : Fintype A.index := Fintype.ofFinite A.index
  let : Fintype A.Face := Fintype.ofFinite A.Face
  let total (x : X) := ∑ a : A.Face, a.weight x
  have htotal (x : X) : 0 < total x := by
    obtain ⟨a,ha⟩ := A.exists_pos_face_weight x
    exact Finset.sum_pos' (fun b _ => b.weight_nonneg x) ⟨a,Finset.mem_univ a,ha⟩
  let norm (x : X) : StdSimplex ℝ A.Face := {
    weights := Finsupp.equivFunOnFinite.symm (fun a => a.weight x / total x)
    nonneg := fun a => div_nonneg (a.weight_nonneg x) (htotal x).le
    total := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp only [Finsupp.coe_equivFunOnFinite_symm,← Finset.sum_div]
      exact div_self (htotal x).ne' }
  have hnorm (x : X) : norm x ∈ A.orderComplexRealization := by
    refine ⟨(norm x).support_weights_nonempty,?_⟩
    intro a ha b hb
    have hpos (c : A.Face) (hc : c ∈ (norm x).weights.support) : 0 < c.weight x := by
      have hn := Finsupp.mem_support_iff.mp hc
      change c.weight x / total x ≠ 0 at hn
      exact lt_of_le_of_ne (c.weight_nonneg x) (fun h => hn (by rw [← h,zero_div]))
    exact a.weight_pos_comparable b x (hpos a ha) (hpos b hb)
  have hc : Continuous norm := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ A.Face).continuous_iff]
    apply continuous_pi
    intro a
    change Continuous (fun x => a.weight x / total x)
    exact a.weight_continuous.div (continuous_finsetSum _ (fun b _ => b.weight_continuous)) (fun x => (htotal x).ne')
  exact ⟨fun x => ⟨norm x,hnorm x⟩,hc.subtype_mk _⟩

theorem orderComplexRealizationMap_support_iff (A : FiniteClassifyingTrivialization f) [CompactSpace X]
    (x : X) (a : A.Face) :
    let _ : Finite A.index := A.finite
    let _ : Fintype A.index := Fintype.ofFinite A.index
    a ∈ (A.orderComplexRealizationMap x).val.weights.support ↔ 0 < a.weight x := by
  let : Finite A.index := A.finite
  let : Fintype A.index := Fintype.ofFinite A.index
  let : Fintype A.Face := Fintype.ofFinite A.Face
  have htotal : 0 < ∑ b : A.Face, b.weight x := by
    obtain ⟨b,hb⟩ := A.exists_pos_face_weight x
    exact Finset.sum_pos' (fun a _ => a.weight_nonneg x) ⟨b,Finset.mem_univ b,hb⟩
  change a ∈ (A.orderComplexRealizationMap x).val.weights.support ↔ 0 < a.weight x
  rw [Finsupp.mem_support_iff]
  change a.weight x / (∑ b : A.Face, b.weight x) ≠ 0 ↔ 0 < a.weight x
  exact ⟨fun h => lt_of_le_of_ne (a.weight_nonneg x) (fun e => h (by rw [← e,zero_div])),
    fun h => (div_pos h htotal).ne'⟩

end FiniteClassifyingTrivialization

end Novikov
