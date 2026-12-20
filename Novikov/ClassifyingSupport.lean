module

public import Novikov.HigherSignature
public import Novikov.RealizationSubcomplex

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Topology
open scoped Classical BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G]

abbrev groupNerve (G : Type u) [Group G] := nerve (SingleObj G)

def nervePrefix {n : SimplexCategory} (x : (groupNerve G).obj (op n)) (i : Fin (n.len + 1)) : G :=
  (show G from x.map (homOfLE (Fin.zero_le i)))

def nerveRatio {n : SimplexCategory} (x : (groupNerve G).obj (op n)) (i j : Fin (n.len + 1)) : G :=
  nervePrefix x j * (nervePrefix x i)⁻¹

lemma nerveRatio_eq_arrow {n : SimplexCategory} (x : (groupNerve G).obj (op n))
    {i j : Fin (n.len + 1)} (h : i ≤ j) : nerveRatio x i j = (show G from x.map (homOfLE h)) := by
  have he := x.map_comp (homOfLE (Fin.zero_le i)) (homOfLE h)
  change nervePrefix x j = (show G from x.map (homOfLE h)) * nervePrefix x i at he
  rw [nerveRatio,he,mul_assoc,mul_inv_cancel,mul_one]

lemma nervePrefix_map {n m : SimplexCategory} (f : n ⟶ m) (x : (groupNerve G).obj (op m))
    (i : Fin (n.len + 1)) : nervePrefix ((groupNerve G).map f.op x) i = nerveRatio x (f 0) (f i) := by
  have h := f.toOrderHom.monotone (Fin.zero_le i)
  change nervePrefix ((groupNerve G).map f.op x) i = nerveRatio x (f.toOrderHom 0) (f.toOrderHom i)
  rw [nerveRatio_eq_arrow x h]
  rfl

lemma nerveRatio_map {n m : SimplexCategory} (f : n ⟶ m) (x : (groupNerve G).obj (op m))
    (i j : Fin (n.len + 1)) : nerveRatio ((groupNerve G).map f.op x) i j = nerveRatio x (f i) (f j) := by
  rw [nerveRatio,nervePrefix_map,nervePrefix_map]
  simp only [nerveRatio,mul_inv_rev,inv_inv]
  group

def groupSimplexLabels {n : SimplexCategory} (x : (groupNerve G).obj (op n)) (t : SimplexWeight n) : Finset G :=
  (t.weights.support.product t.weights.support).image (fun ij => nerveRatio x ij.1 ij.2)

lemma groupSimplexLabels_mem {n : SimplexCategory} (x : (groupNerve G).obj (op n)) (t : SimplexWeight n) (g : G) :
    g ∈ groupSimplexLabels x t ↔ ∃ i ∈ t.weights.support, ∃ j ∈ t.weights.support, nerveRatio x i j = g := by
  simp [groupSimplexLabels,Finset.mem_image,Finset.mem_product,Prod.exists]
  aesop

lemma groupSimplexLabels_map {n m : SimplexCategory} (f : n ⟶ m) (x : (groupNerve G).obj (op m))
    (t : SimplexWeight n) : groupSimplexLabels ((groupNerve G).map f.op x) t = groupSimplexLabels x (StdSimplex.map f t) := by
  ext g
  rw [groupSimplexLabels_mem,groupSimplexLabels_mem,simplexMap_support]
  constructor
  · rintro ⟨i,hi,j,hj,he⟩
    exact ⟨f i,Finset.mem_image_of_mem f hi,f j,Finset.mem_image_of_mem f hj,(nerveRatio_map f x i j).symm.trans he⟩
  · rintro ⟨i,hi,j,hj,he⟩
    obtain ⟨i',hi',rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j',hj',rfl⟩ := Finset.mem_image.mp hj
    exact ⟨i',hi',j',hj',(nerveRatio_map f x i' j').trans he⟩

def classifyingModelLabels : RealizationModel (groupNerve G) → Finset G :=
  Quot.lift (fun r : RealizationRaw (groupNerve G) => groupSimplexLabels r.2.1 r.2.2) (by
    intro a b h
    cases h with
    | step f x t => exact groupSimplexLabels_map f x t)

lemma classifyingModelLabels_mk {n : SimplexCategory} (x : (groupNerve G).obj (op n)) (t : SimplexWeight n) :
    classifyingModelLabels (realizationModelMk (groupNerve G) n x t) = groupSimplexLabels x t := rfl

def groupSimplexValue (w : G → ℝ) {n : SimplexCategory} (x : (groupNerve G).obj (op n)) (t : SimplexWeight n) : ℝ :=
  ∑ i, ∑ j, t.weights i * t.weights j * w (nerveRatio x i j)

lemma groupSimplexValue_finsupp (w : G → ℝ) {n : SimplexCategory} (x : (groupNerve G).obj (op n)) (t : SimplexWeight n) :
    groupSimplexValue w x t = t.weights.sum (fun i a => t.weights.sum (fun j b => a*b*w (nerveRatio x i j))) := by
  simp [groupSimplexValue,Finsupp.sum_fintype]

lemma finsupp_pair_sum_map {α β : Type*} (f : α → β) (t : α →₀ ℝ) (c : β → β → ℝ) :
    (t.mapDomain f).sum (fun i a => (t.mapDomain f).sum (fun j b => a*b*c i j)) =
      t.sum (fun i a => t.sum (fun j b => a*b*c (f i) (f j))) := by
  rw [Finsupp.sum_mapDomain_index (by intro i; simp [Finsupp.sum]) (by intro i a b; simp [Finsupp.sum,add_mul,Finset.sum_add_distrib])]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro i hi
  change (t.mapDomain f).sum (fun j b => t i*b*c (f i) j) = _
  rw [Finsupp.sum_mapDomain_index (by simp) (by intro j a b; ring)]
  rfl

lemma groupSimplexValue_map (w : G → ℝ) {n m : SimplexCategory} (f : n ⟶ m)
    (x : (groupNerve G).obj (op m)) (t : SimplexWeight n) :
    groupSimplexValue w ((groupNerve G).map f.op x) t = groupSimplexValue w x (StdSimplex.map f t) := by
  rw [groupSimplexValue_finsupp,groupSimplexValue_finsupp]
  simp only [nerveRatio_map,StdSimplex.weights_map]
  exact (finsupp_pair_sum_map f t.weights (fun i j => w (nerveRatio x i j))).symm

def classifyingModelValue (w : G → ℝ) : RealizationModel (groupNerve G) → ℝ :=
  Quot.lift (fun r : RealizationRaw (groupNerve G) => groupSimplexValue w r.2.1 r.2.2) (by
    intro a b h
    cases h with
    | step f x t => exact groupSimplexValue_map w f x t)

lemma classifyingModelValue_mk (w : G → ℝ) {n : SimplexCategory} (x : (groupNerve G).obj (op n)) (t : SimplexWeight n) :
    classifyingModelValue w (realizationModelMk (groupNerve G) n x t) = groupSimplexValue w x t := rfl

lemma classifyingModelValue_continuous (w : G → ℝ) : Continuous (classifyingModelValue w) := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  change Continuous (fun r : Σ n : SimplexCategory, Σ _ : (groupNerve G).obj (op n), SimplexWeight n => groupSimplexValue w r.2.1 r.2.2)
  rw [continuous_sigma_iff]
  intro n
  rw [continuous_sigma_iff]
  intro x
  change Continuous (groupSimplexValue w x)
  unfold groupSimplexValue
  fun_prop

lemma groupSimplexValue_lb (w : G → ℝ) (hw : ∀ g, 0 ≤ w g) {n : SimplexCategory}
    (x : (groupNerve G).obj (op n)) (t : SimplexWeight n) (i j : Fin (n.len + 1)) :
    t.weights i * t.weights j * w (nerveRatio x i j) ≤ groupSimplexValue w x t := by
  have h₁ : t.weights i * t.weights j * w (nerveRatio x i j) ≤
      ∑ k, t.weights i * t.weights k * w (nerveRatio x i k) :=
    Finset.single_le_sum (f := fun k => t.weights i * t.weights k * w (nerveRatio x i k))
      (fun _ _ => mul_nonneg (mul_nonneg (t.weights_nonneg _) (t.weights_nonneg _)) (hw _)) (Finset.mem_univ j)
  exact h₁.trans (Finset.single_le_sum (f := fun k => ∑ l, t.weights k * t.weights l * w (nerveRatio x k l))
    (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_nonneg (mul_nonneg (t.weights_nonneg _) (t.weights_nonneg _)) (hw _))) (Finset.mem_univ i))

def classifyingLabelUnion (K : Set (RealizationModel (groupNerve G))) : Set G :=
  {g | ∃ z ∈ K, g ∈ classifyingModelLabels z}

theorem classifyingLabelUnion_finite {K : Set (RealizationModel (groupNerve G))} (hK : IsCompact K) :
    (classifyingLabelUnion K).Finite := by
  by_contra hinf
  let U := classifyingLabelUnion K
  have hU : U.Infinite := hinf
  let e := hU.natEmbedding U
  have hx (n : ℕ) : ∃ z ∈ K, (e n).1 ∈ classifyingModelLabels z := (e n).2
  choose z hzK hz using hx
  let r (n : ℕ) := Classical.choose (Quot.mk_surjective (z n))
  have hr (n : ℕ) : Quot.mk (RealizationRelation (groupNerve G)) (r n) = z n :=
    Classical.choose_spec (Quot.mk_surjective (z n))
  have hlabel (n : ℕ) : (e n).1 ∈ groupSimplexLabels (r n).2.1 (r n).2.2 := by
    have h := hz n
    rw [←hr n] at h
    exact h
  have hpos (n : ℕ) : ∃ i ∈ (r n).2.2.weights.support, ∃ j ∈ (r n).2.2.weights.support,
      nerveRatio (r n).2.1 i j = (e n).1 := (groupSimplexLabels_mem _ _ _).mp (hlabel n)
  choose i hi j hj hratio using hpos
  let c (n : ℕ) := (r n).2.2.weights (i n) * (r n).2.2.weights (j n)
  have hc (n : ℕ) : 0 < c n := mul_pos
    (lt_of_le_of_ne ((r n).2.2.weights_nonneg (i n)) (Ne.symm (Finsupp.mem_support_iff.mp (hi n))))
    (lt_of_le_of_ne ((r n).2.2.weights_nonneg (j n)) (Ne.symm (Finsupp.mem_support_iff.mp (hj n))))
  let w : G → ℝ := fun g => if h : ∃ n, (e n).1 = g then ((h.choose : ℝ) + 1) / c h.choose else 0
  have hw (g : G) : 0 ≤ w g := by
    dsimp only [w]
    split_ifs with h
    · exact div_nonneg (by positivity) (hc h.choose).le
    · exact le_rfl
  have hw' (n : ℕ) : w (e n).1 = ((n : ℝ)+1)/c n := by
    dsimp only [w]
    have h : ∃ k, (e k).1 = (e n).1 := ⟨n,rfl⟩
    rw [dite_eq_left h]
    have hk : h.choose = n := e.injective (Subtype.ext h.choose_spec)
    rw [hk]
  have hlarge (n : ℕ) : (n : ℝ) + 1 ≤ classifyingModelValue w (z n) := by
    have h := groupSimplexValue_lb w hw (r n).2.1 (r n).2.2 (i n) (j n)
    rw [hratio n,hw' n] at h
    change c n * (((n : ℝ)+1)/c n) ≤ _ at h
    rw [mul_div, mul_comm (c n),mul_div_cancel_right₀ _ (hc n).ne'] at h
    rw [←hr n]
    exact h
  obtain ⟨b,hb⟩ := (hK.image (classifyingModelValue_continuous w)).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt b
  have h := (hlarge n).trans (hb ⟨z n,hzK n,rfl⟩)
  linarith

def subgroupNerveMap (H : Subgroup G) : groupNerve H ⟶ groupNerve G :=
  nerveMap ((SingleObj.mapHom H G) H.subtype)

theorem subgroupNerveMap_mono (H : Subgroup G) : Mono (subgroupNerveMap H) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  apply (CategoryTheory.mono_iff_injective _).mpr
  intro a b h
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro j hj
  have he := congrArg (fun x : ComposableArrows (SingleObj G) n.unop.len => (show G from x.map' j (j+1))) h
  change (show H from a.map' j (j+1)) = _
  apply Subtype.ext
  have heq {x y : SingleObj H} (h : x = y) : (show H from eqToHom h) = 1 := by subst y; rfl
  simp only [SingleObj.comp_as_mul,heq]
  change (show H from a.map' j (j+1)).val = ((1 : H) * (show H from b.map' j (j+1)) * 1).val
  rw [one_mul,mul_one]
  exact he

lemma groupSimplex_lift_subgroup (H : Subgroup G) {n : SimplexCategory}
    (x : (groupNerve G).obj (op n)) (h : ∀ (i j : Fin (n.len+1)), nerveRatio x i j ∈ H) :
    ∃ y : (groupNerve H).obj (op n), (subgroupNerveMap H).app (op n) y = x := by
  have hm {i j : Fin (n.len+1)} (f : i ⟶ j) : (show G from x.map f) ∈ H := by
    rw [←show nerveRatio x i j = (show G from x.map f) from nerveRatio_eq_arrow x (leOfHom f)]
    exact h i j
  let y : ComposableArrows (SingleObj H) n.len :=
    { obj := fun _ => SingleObj.star H
      map := fun f => ⟨x.map f,hm f⟩
      map_id := fun i => Subtype.ext (x.map_id i)
      map_comp := fun f g => Subtype.ext (x.map_comp f g) }
  refine ⟨y,?_⟩
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro i hi
  change (show G from x.map' i (i+1)) = _
  simp

theorem classifyingModel_range_of_labels (H : Subgroup G) (z : RealizationModel (groupNerve G))
    (h : ∀ g ∈ classifyingModelLabels z, g ∈ H) : z ∈ Set.range (realizationModelMap (subgroupNerveMap H)) := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  let x' := (groupNerve G).map (simplexSupportIncl t).op x
  have h' (i j : Fin ((simplexSupportObj t).len+1)) : nerveRatio x' i j ∈ H := by
    change nerveRatio ((groupNerve G).map (simplexSupportIncl t).op x) i j ∈ H
    rw [nerveRatio_map]
    apply h
    change _ ∈ groupSimplexLabels x t
    exact (groupSimplexLabels_mem _ _ _).mpr ⟨_,simplexSupportIncl_mem t i,_,simplexSupportIncl_mem t j,rfl⟩
  obtain ⟨y,hy⟩ := groupSimplex_lift_subgroup H x' h'
  refine ⟨realizationModelMk (groupNerve H) (simplexSupportObj t) y (simplexSupportWeights t),?_⟩
  rw [realizationModelMap_mk,hy]
  calc
    _ = realizationModelMk (groupNerve G) n x (StdSimplex.map (simplexSupportIncl t) (simplexSupportWeights t)) :=
      Quot.sound (RealizationRelation.step (simplexSupportIncl t) x (simplexSupportWeights t))
    _ = _ := by rw [simplexSupportWeights_map]; rfl

theorem classifyingSpaceMap_subgroup_closedEmbedding (H : Subgroup G) :
    IsClosedEmbedding (classifyingSpaceMap H.subtype) := by
  let := subgroupNerveMap_mono H
  exact realization_mono_closedEmbedding (subgroupNerveMap H)

theorem classifyingSpace_compact_finitely_generated {K : Set (classifyingSpace G)} (hK : IsCompact K) :
    ∃ H : Subgroup G, Group.FG H ∧ Countable H ∧ K ⊆ Set.range (classifyingSpaceMap H.subtype) := by
  let K' := (realizationToModel (groupNerve G)) '' K
  have hK' : IsCompact K' := hK.image (realizationToModel (groupNerve G)).hom.continuous
  let U := classifyingLabelUnion K'
  let H := Subgroup.closure U
  have hU : U.Finite := classifyingLabelUnion_finite hK'
  let : Finite U := hU.to_subtype
  have hFG : Group.FG H := inferInstanceAs (Group.FG (Subgroup.closure U))
  refine ⟨H,hFG,countable_of_finitely_generated hFG,?_⟩
  intro x hx
  have hLabel : ∀ g ∈ classifyingModelLabels (realizationToModel (groupNerve G) x), g ∈ H := by
    intro g hg
    apply Subgroup.subset_closure
    exact ⟨realizationToModel (groupNerve G) x,⟨x,hx,rfl⟩,hg⟩
  obtain ⟨y,hy⟩ := classifyingModel_range_of_labels H _ hLabel
  refine ⟨realizationFromModel (groupNerve H) y,?_⟩
  change SSet.toTop.map (subgroupNerveMap H) (realizationFromModel (groupNerve H) y) = x
  rw [←realizationModel_naturality,hy]
  exact ConcreteCategory.congr_hom (realizationFromModel_toModel (groupNerve G)) x

theorem classifyingSpace_map_factors_finitely_generated (M : TopCat.{u}) [CompactSpace M]
    (f : M ⟶ classifyingSpace G) : ∃ H : Subgroup G, Group.FG H ∧ Countable H ∧
      ∃ g : M ⟶ classifyingSpace H, g ≫ classifyingSpaceMap H.subtype = f := by
  obtain ⟨H,hH,hc,h⟩ := classifyingSpace_compact_finitely_generated (isCompact_range f.hom.continuous)
  have he (x : M) : ∃ y : classifyingSpace H, classifyingSpaceMap H.subtype y = f x := h ⟨x,rfl⟩
  let p : M → classifyingSpace H := fun x => (he x).choose
  have hp (x : M) : classifyingSpaceMap H.subtype (p x) = f x := (he x).choose_spec
  have hpc : Continuous p := (classifyingSpaceMap_subgroup_closedEmbedding H).isEmbedding.continuous_iff.mpr (by
    have hEq : (fun x => classifyingSpaceMap H.subtype (p x)) = (fun x => f x) := funext hp
    rw [show (fun x => classifyingSpaceMap H.subtype (p x)) = classifyingSpaceMap H.subtype ∘ p from rfl] at hEq
    rw [hEq]
    exact f.hom.continuous)
  refine ⟨H,hH,hc,TopCat.ofHom ⟨p,hpc⟩,?_⟩
  ext x
  exact hp x

end Novikov
