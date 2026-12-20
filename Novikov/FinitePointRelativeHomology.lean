module

public import Novikov.ManifoldLocalHomology

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex Set
open scoped BigOperators Classical Simplicial

namespace Novikov

universe u v

variable {X : TopCat.{u}} {ι : Type v}

private theorem relativePairDegreeMap_id_project (A B : Set X) (h : A⊆B) (n : ℕ)
    (c : relativeSingularDegree A n) :
    relativePairDegreeMap (𝟙 X) A B n c = relativeSingularProject B n c.val := by
  calc
    _ = relativePairDegreeMap (𝟙 X) A B n (relativeSingularProject A n c.val) :=
      congrArg (relativePairDegreeMap (𝟙 X) A B n) (basisProjection_retract _ c).symm
    _ = _ := by
      rw [relativePairDegreeMap_project _ _ _ (show Set.MapsTo (𝟙 X) A B from h),TopCat.toSSet.map_id,
        freeSimplicialMap_eq_mapDomain]
      change relativeSingularProject B n (Finsupp.mapDomain id c.val) = _
      rw [Finsupp.mapDomain_id]

private def relativeSmallPairProjectionDegree (A B : Set X) (h : A⊆B) (U : ι → Set X) (n : ℕ) :
    relativeSmallSubmodule A U n →ₗ[ℚ] relativeSmallSubmodule B U n :=
  ((relativePairDegreeMap (𝟙 X) A B n).comp (relativeSmallSubmodule A U n).subtype).codRestrict _
    (fun c => by
      change (relativePairDegreeMap (𝟙 X) A B n c.val).val∈smallSingularSubmodule U n
      rw [relativePairDegreeMap_id_project A B h,basisProjection_apply,mem_smallSingularSubmodule]
      intro s hs
      rw [Finsupp.support_filter] at hs
      exact (mem_smallSingularSubmodule _ _ _).mp c.property s (Finset.mem_filter.mp hs).1)

private def relativeSmallPairProjection (A B : Set X) (h : A⊆B) (U : ι → Set X) :
    relativeSmallComplex A U ⟶ relativeSmallComplex B U :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (relativeSmallPairProjectionDegree A B h U n)) (by
    intro n
    rw [relativeSmallComplex_d,relativeSmallComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact relativePairDegreeMap_boundary (𝟙 X) A B (show Set.MapsTo (𝟙 X) A B from h) n c.val)

private theorem relativeSmallPairProjection_natural (A B : Set X) (h : A⊆B) (U : ι → Set X) :
    relativeSmallPairProjection A B h U ≫ relativeSmallInclusion B U =
      relativeSmallInclusion A U ≫
        relativePairComplexMap (𝟙 X) A B (show Set.MapsTo (𝟙 X) A B from h) := by
  ext n : 1
  rfl

def finitePointCover (x : ι → X) (V : ι → Set X) (j : Option ι) : Set X :=
  match j with
  | none => (Set.range x)ᶜ
  | some i => V i

private theorem finitePointCover_subset (x : ι → X) (V : ι → Set X)
    (hxV : ∀ i, x i∈V i) (hd : Pairwise fun i j => Disjoint (V i) (V j))
    (i : ι) (j : Option ι) : finitePointCover x V j ⊆ ({x i}ᶜ : Set X) ∨
      finitePointCover x V j ⊆ V i := by
  cases j with
  | none =>
    left
    intro a ha
    change a ≠ x i
    intro h
    exact ha ⟨i,h.symm⟩
  | some j =>
    by_cases he : j=i
    · subst j
      exact Or.inr (Subset.rfl)
    · left
      intro a ha
      change a ≠ x i
      intro h
      exact Set.disjoint_left.mp (hd he) ha (h.symm ▸ hxV i)

private def smallPointNeighborhoodIso (x : ι → X) (V : ι → Set X)
    (hxV : ∀ i, x i∈V i) (hd : Pairwise fun i j => Disjoint (V i) (V j)) (i : ι) :
    relativeSmallComplex (X:=TopCat.of (V i))
      ((Subtype.val : V i → X) ⁻¹' ({x i}ᶜ : Set X))
        (fun j => (Subtype.val : V i → X) ⁻¹' finitePointCover x V j) ≅
      relativeSmallComplex ({x i}ᶜ : Set X) (finitePointCover x V) := by
  let f := relativeSmallSubspaceComplexMap ({x i}ᶜ : Set X) (V i) (finitePointCover x V)
  have hn (n : ℕ) : IsIso (f.f n) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (relativeSmallSubspaceMap_bijective ({x i}ᶜ : Set X) (V i) (finitePointCover x V)
        (finitePointCover_subset x V hxV hd i) n)
  have : IsIso f := HomologicalComplex.Hom.isIso_of_components _
  exact asIso f

theorem finitePointNeighborhood_pair_eq (x : ι → X) (V : ι → Set X)
    (hxV : ∀ i, x i∈V i) (hd : Pairwise fun i j => Disjoint (V i) (V j)) (i : ι) :
    (Subtype.val : V i → X) ⁻¹' ({x i}ᶜ : Set X) =
      (Subtype.val : V i → X) ⁻¹' (Set.range x)ᶜ := by
  ext a
  change a.val ≠ x i ↔ a.val∉Set.range x
  refine ⟨fun h ⟨j,hj⟩ => ?_,fun h he => h ⟨i,he.symm⟩⟩
  by_cases hji : j=i
  · exact h (hji ▸ hj.symm)
  · exact Set.disjoint_left.mp (hd hji) (hxV j) (hj.symm ▸ a.property)

private theorem relativeSubspaceMap_congr_pair {A B C : Set X}
    (h : (Subtype.val : C → X) ⁻¹' A=(Subtype.val : C → X) ⁻¹' B)
    (n : ℕ) (c : relativeSingularDegree (X:=TopCat.of C) ((Subtype.val : C → X) ⁻¹' A) n) :
    (relativeSubspaceMap B C n (h ▸ c)).val=(relativeSubspaceMap A C n c).val := by
  rw [relativeSubspaceMap_coe,relativeSubspaceMap_coe]
  have hh {P Q : Set C} (hPQ : P=Q) (c : relativeSingularDegree (X:=TopCat.of C) P n) :
      (show relativeSingularDegree (X:=TopCat.of C) Q n from hPQ ▸ c).val=c.val := by
    subst Q
    rfl
  exact congrArg (freeSimplicialMap (singularSubspaceMap C) n) (hh h c)

private theorem relativeSubspaceComplex_congr_pair
    {X : TopCat.{u}} {A B : Set X} (h : A=B) (n : ℕ)
    (c : relativeSingularDegree A n) :
    (eqToHom (congrArg (relativeSingularComplex (X:=X)) h)).f n c=(h ▸ c : relativeSingularDegree B n) := by
  subst B
  rw [eqToHom_refl,HomologicalComplex.id_f]
  rfl

def finitePointToLocal (x : ι → X) (i : ι) :
    relativeSingularComplex (Set.range x)ᶜ ⟶ relativeSingularComplex ({x i}ᶜ : Set X) :=
  relativePairComplexMap (𝟙 X) _ _ (fun _ ha he => ha ⟨i,(Set.mem_singleton_iff.mp he).symm⟩)

private theorem finitePoint_to_local_subset (x : ι → X) (i : ι) :
    (Set.range x)ᶜ ⊆ ({x i}ᶜ : Set X) := fun _ ha he =>
  ha ⟨i,(Set.mem_singleton_iff.mp he).symm⟩

private def finitePointSmallPiece (x : ι → X) (V : ι → Set X)
    (hxV : ∀ i, x i∈V i) (hd : Pairwise fun i j => Disjoint (V i) (V j)) (i : ι) :
    relativeSmallComplex (Set.range x)ᶜ (finitePointCover x V) ⟶
      relativeSingularComplex (X:=TopCat.of (V i)) ((Subtype.val : V i → X) ⁻¹' ({x i}ᶜ : Set X)) :=
  relativeSmallPairProjection _ _ (finitePoint_to_local_subset x i) (finitePointCover x V) ≫
    (smallPointNeighborhoodIso x V hxV hd i).inv ≫ relativeSmallInclusion _ _

def finitePointNeighborhoodInclusion (x : ι → X) (V : ι → Set X)
    (hxV : ∀ i, x i∈V i) (hd : Pairwise fun i j => Disjoint (V i) (V j)) (i : ι) :
    relativeSingularComplex (X:=TopCat.of (V i)) ((Subtype.val : V i → X) ⁻¹' ({x i}ᶜ : Set X)) ⟶
      relativeSingularComplex (Set.range x)ᶜ :=
  eqToHom (congrArg (relativeSingularComplex (X:=TopCat.of (V i)))
    (finitePointNeighborhood_pair_eq x V hxV hd i)) ≫ relativeSubspaceComplexMap _ _

private theorem finitePointSmallPiece_natural (x : ι → X) (V : ι → Set X)
    (hxV : ∀ i, x i∈V i) (hd : Pairwise fun i j => Disjoint (V i) (V j)) (i : ι) :
    finitePointSmallPiece x V hxV hd i ≫ relativeSubspaceComplexMap ({x i}ᶜ : Set X) (V i) =
      relativeSmallInclusion (Set.range x)ᶜ (finitePointCover x V) ≫ finitePointToLocal x i := by
  unfold finitePointSmallPiece
  rw [Category.assoc,Category.assoc,←relativeSmallSubspace_natural]
  have he : relativeSmallSubspaceComplexMap ({x i}ᶜ : Set X) (V i) (finitePointCover x V) =
    (smallPointNeighborhoodIso x V hxV hd i).hom := rfl
  rw [he,Iso.inv_hom_id_assoc]
  exact relativeSmallPairProjection_natural _ _ (finitePoint_to_local_subset x i) _

private theorem finitePoint_small_filters [Fintype ι] (x : ι → X) (V : ι → Set X)
    (hxV : ∀ i, x i∈V i) (hd : Pairwise fun i j => Disjoint (V i) (V j)) (n : ℕ)
    (c : relativeSmallSubmodule (Set.range x)ᶜ (finitePointCover x V) n) :
    ∑ i, (relativeSingularProject ({x i}ᶜ : Set X) n c.val.val).val=c.val.val := by
  ext s
  rw [Finsupp.finsetSum_apply]
  by_cases hs : s∈c.val.val.support
  · have hA : ¬singularSimplexRange X n s ⊆ (Set.range x)ᶜ :=
      (Finsupp.mem_supported ℚ c.val.val).mp c.val.property hs
    obtain ⟨j,hj⟩ := (mem_smallSingularSubmodule _ _ _).mp c.property s hs
    cases j with
    | none => exact (hA hj).elim
    | some i =>
      have hi : ¬singularSimplexRange X n s ⊆ ({x i}ᶜ : Set X) := by
        intro he
        apply hA
        intro a ha ⟨j,hja⟩
        by_cases hji : j=i
        · exact he ha (Set.mem_singleton_iff.mpr (hji ▸ hja.symm))
        · exact Set.disjoint_left.mp (hd hji) (hxV j) (hja.symm ▸ hj ha)
      rw [Finset.sum_eq_single i]
      · exact Finsupp.filter_apply_pos (fun t => t∉singularInside ({x i}ᶜ : Set X) n)
          c.val.val (show s∉singularInside ({x i}ᶜ : Set X) n from hi)
      · intro j _ hji
        have hsub : singularSimplexRange X n s ⊆ ({x j}ᶜ : Set X) := by
          intro a ha he
          have haj : a=x j := Set.mem_singleton_iff.mp he
          exact Set.disjoint_left.mp (hd hji) (hxV j) (haj ▸ hj ha)
        exact Finsupp.filter_apply_neg (fun t => t∉singularInside ({x j}ᶜ : Set X) n)
          c.val.val (fun h => h hsub)
      · exact fun h => (h (Finset.mem_univ i)).elim
  · have hz : c.val.val s=0 := Finsupp.notMem_support_iff.mp hs
    rw [hz]
    apply Finset.sum_eq_zero
    intro i _
    rw [basisProjection_apply,Finsupp.filter_apply,hz,ite_self]

private theorem finitePointSmallPiece_sum [Fintype ι] (x : ι → X) (V : ι → Set X)
    (hxV : ∀ i, x i∈V i) (hd : Pairwise fun i j => Disjoint (V i) (V j)) :
    ∑ i, finitePointSmallPiece x V hxV hd i ≫ finitePointNeighborhoodInclusion x V hxV hd i =
      relativeSmallInclusion (Set.range x)ᶜ (finitePointCover x V) := by
  let f i := finitePointSmallPiece x V hxV hd i ≫ finitePointNeighborhoodInclusion x V hxV hd i
  change ∑ i, f i = _
  ext n : 1
  have hn : (∑ i, f i).f n=∑ i, (f i).f n :=
    (HomologicalComplex.eval (ModuleCat ℚ) (ComplexShape.down ℕ) n).map_sum f Finset.univ
  rw [hn]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  rw [ModuleCat.hom_sum,LinearMap.sum_apply]
  let v (i : ι) : relativeSingularDegree (Set.range x)ᶜ n := (f i).f n c
  change (∑ i, v i).val=c.val.val
  refine (Submodule.coe_sum (relativeSingularDegree (Set.range x)ᶜ n) v Finset.univ).trans ?_
  refine Eq.trans ?_ (finitePoint_small_filters x V hxV hd n c)
  apply Finset.sum_congr rfl
  intro i _
  let w := (finitePointSmallPiece x V hxV hd i).f n c
  change (relativeSubspaceMap (Set.range x)ᶜ (V i) n
    ((eqToHom (congrArg (relativeSingularComplex (X:=TopCat.of (V i)))
      (finitePointNeighborhood_pair_eq x V hxV hd i))).f n w)).val=_
  have hpair := finitePointNeighborhood_pair_eq x V hxV hd i
  refine (congrArg (fun d : relativeSingularDegree (X:=TopCat.of (V i))
    ((Subtype.val : V i → X) ⁻¹' (Set.range x)ᶜ) n =>
      (relativeSubspaceMap (Set.range x)ᶜ (V i) n d).val)
    (relativeSubspaceComplex_congr_pair hpair n w)).trans ?_
  refine (relativeSubspaceMap_congr_pair hpair n w).trans ?_
  have he := ConcreteCategory.congr_hom
    (congrArg (fun g => g.f n) (finitePointSmallPiece_natural x V hxV hd i)) c
  change relativeSubspaceMap ({x i}ᶜ : Set X) (V i) n w =
    relativePairDegreeMap (𝟙 X) (Set.range x)ᶜ ({x i}ᶜ : Set X) n c.val at he
  rw [relativePairDegreeMap_id_project _ _ (finitePoint_to_local_subset x i)] at he
  exact congrArg Subtype.val he

def pointNeighborhoodRelativeHomologyIso [T2Space X]
    (V : Set X) (hV : IsOpen V) (x : X) (hx : x∈V) (q : ℕ) :
    (relativeSingularComplex (X:=TopCat.of V) ((Subtype.val : V → X) ⁻¹' ({x}ᶜ : Set X))).homology q
      ≅ rationalLocalHomology X x q := by
  have h : closure Vᶜ ⊆ interior ({x}ᶜ : Set X) := by
    rw [hV.isClosed_compl.closure_eq,isOpen_compl_singleton.interior_eq]
    intro a ha he
    exact ha ((Set.mem_singleton_iff.mp he).symm ▸ hx)
  have he := relativeSingularExcision ({x}ᶜ : Set X) Vᶜ h
  rw [compl_compl] at he
  exact asIso (homologyMap (relativeSubspaceComplexMap ({x}ᶜ : Set X) V) q)

theorem finitePointRelativeHomology_sum [T2Space X] [Fintype ι]
    (x : ι → X) (V : ι → Set X) (ho : ∀ i, IsOpen (V i)) (hxV : ∀ i, x i∈V i)
    (hd : Pairwise fun i j => Disjoint (V i) (V j)) (q : ℕ)
    (z : (relativeSingularComplex (Set.range x)ᶜ).homology q) :
    (∑ i, homologyMap (finitePointNeighborhoodInclusion x V hxV hd i) q
      ((pointNeighborhoodRelativeHomologyIso (V i) (ho i) (x i) (hxV i) q).inv
        (homologyMap (finitePointToLocal x i) q z)))=z := by
  let U := finitePointCover x V
  have hopen (i : Option ι) : IsOpen (U i) := by
    cases i with
    | none => exact (Set.finite_range x).isClosed.isOpen_compl
    | some i => exact ho i
  have hcov : (Set.univ : Set X) ⊆ ⋃ i, U i := by
    intro a _
    by_cases ha : a∈Set.range x
    · obtain ⟨i,rfl⟩ := ha
      exact Set.mem_iUnion.mpr ⟨some i,hxV i⟩
    · exact Set.mem_iUnion.mpr ⟨none,ha⟩
  let F := homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) q
  let inc := relativeSmallInclusion (Set.range x)ᶜ U
  have : QuasiIso inc := relativeSmallInclusion_quasiIso (Set.range x)ᶜ U hopen hcov
  have hz : Function.Surjective (F.map inc) :=
    ((ConcreteCategory.isIso_iff_bijective (homologyMap inc q)).mp inferInstance).2
  obtain ⟨a,rfl⟩ := hz z
  have he (i : ι) :
      (pointNeighborhoodRelativeHomologyIso (V i) (ho i) (x i) (hxV i) q).inv
        (homologyMap (finitePointToLocal x i) q (F.map inc a)) =
          F.map (finitePointSmallPiece x V hxV hd i) a := by
    let e := pointNeighborhoodRelativeHomologyIso (V i) (ho i) (x i) (hxV i) q
    apply ((ConcreteCategory.isIso_iff_bijective e.hom).mp inferInstance).1
    change e.hom (e.inv (F.map (finitePointToLocal x i) (F.map inc a))) =
      F.map (relativeSubspaceComplexMap ({x i}ᶜ : Set X) (V i)) (F.map (finitePointSmallPiece x V hxV hd i) a)
    have h : F.map inc ≫ F.map (finitePointToLocal x i) =
        F.map (finitePointSmallPiece x V hxV hd i) ≫ F.map (relativeSubspaceComplexMap ({x i}ᶜ : Set X) (V i)) := by
      rw [←F.map_comp,←F.map_comp,finitePointSmallPiece_natural]
    exact (ConcreteCategory.congr_hom e.inv_hom_id _).trans (ConcreteCategory.congr_hom h a)
  simp only [he]
  let g i := finitePointSmallPiece x V hxV hd i ≫ finitePointNeighborhoodInclusion x V hxV hd i
  have hsum := congrArg F.map (finitePointSmallPiece_sum x V hxV hd)
  change F.map (∑ i, g i)=F.map inc at hsum
  rw [F.map_sum] at hsum
  have h := congrArg (fun f => f.hom a) hsum
  rw [ModuleCat.hom_sum,LinearMap.sum_apply] at h
  apply Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro i _
  exact (ConcreteCategory.congr_hom (F.map_comp (finitePointSmallPiece x V hxV hd i)
    (finitePointNeighborhoodInclusion x V hxV hd i)) a).symm

section Maps

variable {Y : TopCat.{u}} {f : X ⟶ Y} {y : Y}

theorem finitePoint_mapsTo_complement (x : ι → X) (hf : (f : X → Y) ⁻¹' {y}=Set.range x) :
    Set.MapsTo f (Set.range x)ᶜ ({y}ᶜ : Set Y) := by
  intro a ha he
  exact ha (hf ▸ he)

theorem finitePointNeighborhood_mapsTo_complement (x : ι → X) (V : ι → Set X)
    (hxV : ∀ i, x i∈V i) (hd : Pairwise fun i j => Disjoint (V i) (V j))
    (hf : (f : X → Y) ⁻¹' {y}=Set.range x) (i : ι) :
    Set.MapsTo (singularSubspaceIncl (V i) ≫ f)
      ((Subtype.val : V i → X) ⁻¹' ({x i}ᶜ : Set X)) ({y}ᶜ : Set Y) := by
  rw [finitePointNeighborhood_pair_eq x V hxV hd i]
  exact (finitePoint_mapsTo_complement x hf).comp (fun _ ha => ha)

theorem relativePairComplexMap_source_congr
    {A A' : Set X} {B : Set Y} (h : A=A') (p : Set.MapsTo f A' B) :
    eqToHom (congrArg (relativeSingularComplex (X:=X)) h) ≫ relativePairComplexMap f A' B p =
      relativePairComplexMap f A B (h.symm ▸ p) := by
  subst A'
  rw [eqToHom_refl,Category.id_comp]

private theorem finitePointNeighborhoodInclusion_comp (x : ι → X) (V : ι → Set X)
    (hxV : ∀ i, x i∈V i) (hd : Pairwise fun i j => Disjoint (V i) (V j))
    (hf : (f : X → Y) ⁻¹' {y}=Set.range x) (i : ι) :
    finitePointNeighborhoodInclusion x V hxV hd i ≫
      relativePairComplexMap f (Set.range x)ᶜ ({y}ᶜ : Set Y) (finitePoint_mapsTo_complement x hf) =
    relativePairComplexMap (singularSubspaceIncl (V i) ≫ f) _ _ (finitePointNeighborhood_mapsTo_complement x V hxV hd hf i) := by
  unfold finitePointNeighborhoodInclusion
  rw [Category.assoc]
  let A : Set X := (Set.range x)ᶜ
  let g := singularSubspaceIncl (V i)
  have hp : Set.MapsTo g ((Subtype.val : V i → X) ⁻¹' A) A := fun _ ha => ha
  have hsub : relativeSubspaceComplexMap (Set.range x)ᶜ (V i) =
      relativePairComplexMap g ((Subtype.val : V i → X) ⁻¹' A) A hp := rfl
  have he := relativePairComplexMap_comp g f ((Subtype.val : V i → X) ⁻¹' A)
    A ({y}ᶜ : Set Y) hp (finitePoint_mapsTo_complement x hf)
  rw [hsub,←he]
  exact relativePairComplexMap_source_congr (finitePointNeighborhood_pair_eq x V hxV hd i) _

theorem finitePointRelativePush_sum [T2Space X] [Fintype ι]
    (x : ι → X) (V : ι → Set X) (ho : ∀ i, IsOpen (V i)) (hxV : ∀ i, x i∈V i)
    (hd : Pairwise fun i j => Disjoint (V i) (V j))
    (hf : (f : X → Y) ⁻¹' {y}=Set.range x) (q : ℕ)
    (z : (freeSimplicialComplex (TopCat.toSSet.obj X)).homology q) :
    homologyMap (relativeSingularComplexProjection ({y}ᶜ : Set Y)) q
      (homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map f)) q z) =
    ∑ i, homologyMap (relativePairComplexMap (singularSubspaceIncl (V i) ≫ f) _ _
        (finitePointNeighborhood_mapsTo_complement x V hxV hd hf i)) q
      ((pointNeighborhoodRelativeHomologyIso (V i) (ho i) (x i) (hxV i) q).inv
        (homologyMap (relativeSingularComplexProjection ({x i}ᶜ : Set X)) q z)) := by
  let p := relativeSingularComplexProjection ((Set.range x)ᶜ : Set X)
  let g := relativePairComplexMap f (Set.range x)ᶜ ({y}ᶜ : Set Y) (finitePoint_mapsTo_complement x hf)
  have hg := relativePairComplexMap_projection f (Set.range x)ᶜ ({y}ᶜ : Set Y) (finitePoint_mapsTo_complement x hf)
  have h₁ : homologyMap (relativeSingularComplexProjection ({y}ᶜ : Set Y)) q
      (homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map f)) q z) =
        homologyMap g q (homologyMap p q z) := by
    have h := congrArg (fun t => homologyMap t q) hg.symm
    rw [homologyMap_comp,homologyMap_comp] at h
    exact ConcreteCategory.congr_hom h z
  rw [h₁,←finitePointRelativeHomology_sum x V ho hxV hd q (homologyMap p q z)]
  let H := (homologyMap g q).hom
  change H (∑ i : ι, _) = _
  rw [map_sum H]
  apply Finset.sum_congr rfl
  intro i _
  have hp : p ≫ finitePointToLocal x i = relativeSingularComplexProjection ({x i}ᶜ : Set X) := by
    unfold p finitePointToLocal
    have hh : Set.MapsTo (𝟙 X) (Set.range x)ᶜ ({x i}ᶜ : Set X) := finitePoint_to_local_subset x i
    rw [relativePairComplexMap_projection (𝟙 X) (Set.range x)ᶜ ({x i}ᶜ : Set X) hh,TopCat.toSSet.map_id]
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change relativeSingularProject ({x i}ᶜ : Set X) n (freeSimplicialMap (𝟙 _) n c)=_
    have hc : (freeSimplicialMap (𝟙 (TopCat.toSSet.obj X)) n) c=c :=
      (freeSimplicialMap_eq_mapDomain (𝟙 (TopCat.toSSet.obj X)) n c).trans Finsupp.mapDomain_id
    exact congrArg (relativeSingularProject ({x i}ᶜ : Set X) n) hc
  have hx : homologyMap (finitePointToLocal x i) q (homologyMap p q z) =
      homologyMap (relativeSingularComplexProjection ({x i}ᶜ : Set X)) q z := by
    have h := congrArg (fun t => homologyMap t q) hp
    rw [homologyMap_comp] at h
    exact ConcreteCategory.congr_hom h z
  rw [hx]
  have h := congrArg (fun t => homologyMap t q) (finitePointNeighborhoodInclusion_comp x V hxV hd hf i)
  rw [homologyMap_comp] at h
  exact ConcreteCategory.congr_hom h _

end Maps

def pointNeighborhoodLocalPush [T2Space X] {Y : TopCat.{u}} (f : X ⟶ Y)
    (U : Set X) (ho : IsOpen U) (x : X) (hx : x∈U) (y : Y)
    (hf : Set.MapsTo (singularSubspaceIncl U ≫ f)
      ((Subtype.val : U → X) ⁻¹' ({x}ᶜ : Set X)) ({y}ᶜ : Set Y)) (q : ℕ) :
    rationalLocalHomology X x q →ₗ[ℚ] rationalLocalHomology Y y q :=
  (homologyMap (relativePairComplexMap (singularSubspaceIncl U ≫ f) _ _ hf) q).hom.comp
    (pointNeighborhoodRelativeHomologyIso U ho x hx q).inv.hom

private theorem relativePairComplexMap_congr_morphism {Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : f=g) {A : Set X} {B : Set Y} (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) :
    relativePairComplexMap f A B hf=relativePairComplexMap g A B hg := by
  subst g
  rfl

theorem pointNeighborhoodLocalPush_natural {Y Z : TopCat.{u}} [T2Space X] [T2Space Z]
    (f : X ⟶ Y) (g : Z ⟶ Y) (r : X ⟶ Z) (hfg : r ≫ g=f)
    (U : Set X) (V : Set Z) (hU : IsOpen U) (hV : IsOpen V)
    (x : X) (hxu : x∈U) (z : Z) (hzv : z∈V) (y : Y)
    (hr : Set.MapsTo r ({x}ᶜ : Set X) ({z}ᶜ : Set Z)) (hrUV : Set.MapsTo r U V)
    (hf : Set.MapsTo (singularSubspaceIncl U ≫ f)
      ((Subtype.val : U → X) ⁻¹' ({x}ᶜ : Set X)) ({y}ᶜ : Set Y))
    (hg : Set.MapsTo (singularSubspaceIncl V ≫ g)
      ((Subtype.val : V → Z) ⁻¹' ({z}ᶜ : Set Z)) ({y}ᶜ : Set Y))
    (q : ℕ) (a : rationalLocalHomology X x q) :
    pointNeighborhoodLocalPush g V hV z hzv y hg q
      (homologyMap (relativePairComplexMap r _ _ hr) q a) =
    pointNeighborhoodLocalPush f U hU x hxu y hf q a := by
  let A : Set X := {x}ᶜ
  let B : Set Z := {z}ᶜ
  let C : Set Y := {y}ᶜ
  let A' := (Subtype.val : U → X) ⁻¹' A
  let B' := (Subtype.val : V → Z) ⁻¹' B
  let p := singularSubspaceIncl U
  let t := singularSubspaceIncl V
  let s : TopCat.of U ⟶ TopCat.of V := TopCat.ofHom
    ⟨fun u => ⟨r u.val,hrUV u.property⟩,(r.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hs : Set.MapsTo s A' B' := fun _ h => hr h
  have hcomm : s ≫ t=p ≫ r := rfl
  have hp : Set.MapsTo p A' A := fun _ h => h
  have ht : Set.MapsTo t B' B := fun _ h => h
  let F := homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) q
  let e := pointNeighborhoodRelativeHomologyIso U hU x hxu q
  let e' := pointNeighborhoodRelativeHomologyIso V hV z hzv q
  let R := relativePairComplexMap r A B hr
  let S := relativePairComplexMap s A' B' hs
  let P := relativePairComplexMap p A' A hp
  let T := relativePairComplexMap t B' B ht
  let M := relativePairComplexMap (p ≫ f) A' C hf
  let N := relativePairComplexMap (t ≫ g) B' C hg
  have ha : S ≫ T=P ≫ R := by
    have h₁ := relativePairComplexMap_comp s t A' B' B hs ht
    have h₂ := relativePairComplexMap_comp p r A' A B hp hr
    show relativePairComplexMap s A' B' hs ≫ relativePairComplexMap t B' B ht =
      relativePairComplexMap p A' A hp ≫ relativePairComplexMap r A B hr
    exact h₁.symm.trans ((relativePairComplexMap_congr_morphism hcomm _ _).trans h₂)
  have hb : S ≫ N=M := by
    have h₁ := relativePairComplexMap_comp s (t ≫ g) A' B' C hs hg
    show relativePairComplexMap s A' B' hs ≫ relativePairComplexMap (t ≫ g) B' C hg =
      relativePairComplexMap (p ≫ f) A' C hf
    have h₂ : s ≫ t ≫ g=p ≫ f := by rw [←Category.assoc,hcomm,Category.assoc,hfg]
    exact h₁.symm.trans (relativePairComplexMap_congr_morphism h₂ _ hf)
  have hE : e'.inv (F.map R a)=F.map S (e.inv a) := by
    apply ((ConcreteCategory.isIso_iff_bijective e'.hom).mp inferInstance).1
    have h := congrArg F.map ha
    rw [F.map_comp,F.map_comp] at h
    have h₁ : F.map P (e.inv a)=a := ConcreteCategory.congr_hom e.inv_hom_id a
    have h₂ : e'.hom (e'.inv (F.map R a))=F.map R a := ConcreteCategory.congr_hom e'.inv_hom_id _
    change e'.hom (e'.inv (F.map R a)) = F.map T (F.map S (e.inv a))
    exact h₂.trans ((congrArg (F.map R) h₁.symm).trans (ConcreteCategory.congr_hom h.symm (e.inv a)))
  change F.map N (e'.inv (F.map R a))=F.map M (e.inv a)
  rw [hE]
  have h := congrArg F.map hb
  rw [F.map_comp] at h
  exact ConcreteCategory.congr_hom h (e.inv a)

end Novikov
