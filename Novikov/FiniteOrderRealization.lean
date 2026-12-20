module

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
public import Mathlib.Data.Finset.Sort
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Order.Preorder.Chain
public import Novikov.RealizationHomology

@[expose] public section

noncomputable section

open CategoryTheory Convexity Opposite Set Topology
open scoped Classical Simplicial

namespace Novikov

universe u

variable (P : Type u) [PartialOrder P]

theorem finiteOrderNerve_finite [Finite P] : SSet.Finite (nerve P) where
  finite := by
    let f (x : (nerve P).N) := Set.range x.simplex.obj
    apply Finite.of_injective f
    intro a b h
    apply SSet.N.subcomplex_injective
    exact le_antisymm ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).mpr h.le)
      ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).mpr h.ge)

theorem realizationModel_compactSpace_of_finite (S : SSet.{u}) [S.Finite] : CompactSpace (RealizationModel S) := by
  let cell (a : S.N) := Set.range (realizationModelMk S ⦋a.dim⦌ a.simplex)
  have hc (a : S.N) : IsCompact (cell a) := isCompact_range (realizationModelSimplex S _ _).continuous
  have cover : (⋃ a : S.N, cell a) = univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨r,rfl⟩ := Quot.mk_surjective z
    let d := realizationSupportDecomposition S r
    exact Set.mem_iUnion.mpr ⟨SSet.N.mk d.simplex.val d.simplex.property,
      StdSimplex.map d.epi (simplexSupportWeights r.2.2),realizationNormalRaw_represents S r⟩
  exact ⟨cover ▸ isCompact_iUnion hc⟩

def orderChainWeightSpace : Set (StdSimplex ℝ P) :=
  {t | ∀ a ∈ t.weights.support, ∀ b ∈ t.weights.support, a ≤ b ∨ b ≤ a}

def orderNerveWeightsRaw (r : RealizationRaw (nerve P)) : StdSimplex ℝ P :=
  r.2.2.map r.2.1.obj

theorem orderNerveWeightsRaw_mem (r : RealizationRaw (nerve P)) :
    orderNerveWeightsRaw P r ∈ orderChainWeightSpace P := by
  intro a ha b hb
  change a ∈ (r.2.2.map r.2.1.obj).weights.support at ha
  change b ∈ (r.2.2.map r.2.1.obj).weights.support at hb
  rw [StdSimplex.weights_map] at ha hb
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support ha)
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hb)
  exact (le_total i j).imp (fun h => r.2.1.monotone h) (fun h => r.2.1.monotone h)

def orderNerveWeights : C(RealizationModel (nerve P),orderChainWeightSpace P) := by
  let f : RealizationModel (nerve P) → StdSimplex ℝ P :=
    Quot.lift (orderNerveWeightsRaw P) (by
      intro a b h
      cases h with
      | step g y t =>
        change t.map (y.obj ∘ ⇑g) = (t.map g).map y.obj
        exact StdSimplex.map_comp t g y.obj)
  have hc : Continuous f := by
    apply isQuotientMap_quot_mk.continuous_iff.mpr
    change Continuous (fun r : Σ n : SimplexCategory, Σ _ : (nerve P).obj (op n), SimplexWeight n => orderNerveWeightsRaw P r)
    rw [continuous_sigma_iff]
    intro n
    rw [continuous_sigma_iff]
    intro x
    exact StdSimplex.continuous_map ℝ x.obj
  exact ⟨fun z => ⟨f z,Quot.inductionOn z (orderNerveWeightsRaw_mem P)⟩,hc.subtype_mk _⟩

theorem orderNerveWeights_mk (n : SimplexCategory) (a : (nerve P).obj (op n)) (t : SimplexWeight n) :
    (orderNerveWeights P (realizationModelMk (nerve P) n a t)).val = t.map a.obj := rfl

theorem orderNerveWeights_map {Q : Type u} [PartialOrder Q] (F : P ⥤ Q) (z : RealizationModel (nerve P)) :
    (orderNerveWeights Q (realizationModelMap (nerveMap F) z)).val =
      (orderNerveWeights P z).val.map F.obj := by
  obtain ⟨⟨n,a,t⟩,rfl⟩ := Quot.mk_surjective z
  change (orderNerveWeights Q (realizationModelMap (nerveMap F) (realizationModelMk _ n a t))).val =
    (orderNerveWeights P (realizationModelMk _ n a t)).val.map F.obj
  rw [realizationModelMap_mk,orderNerveWeights_mk,orderNerveWeights_mk]
  exact StdSimplex.map_comp t a.obj F.obj

theorem orderNerveWeights_surjective : Function.Surjective (orderNerveWeights P) := by
  intro q
  let s := q.val.weights.support
  have hchain : IsChain (· < ·) (s : Set P) := by
    intro a ha b hb hab
    exact (q.property a ha b hb).imp (fun h => lt_of_le_of_ne h hab) (fun h => lt_of_le_of_ne h hab.symm)
  let : LinearOrder s := hchain.linearOrder
  let n := s.card - 1
  have hs : 0 < s.card := Finset.card_pos.mpr q.val.support_weights_nonempty
  let e : Fin (n + 1) ≃o s := Fintype.orderIsoFinOfCardEq _
    ((Fintype.card_coe s).trans (Nat.sub_add_cancel hs).symm)
  let label (i : Fin (n + 1)) : P := (e i).val
  have hlabel : Monotone label := fun _ _ h => e.monotone h
  let a : (nerve P).obj (op ⦋n⦌) := hlabel.functor
  obtain ⟨t,ht⟩ := (StdSimplex.mem_range_map_iff a.obj q.val).mpr (by
    intro v hv
    apply Finsupp.notMem_support_iff.mp
    intro h
    exact hv ⟨e.symm ⟨v,h⟩,congrArg Subtype.val (e.apply_symm_apply ⟨v,h⟩)⟩)
  exact ⟨realizationModelMk _ ⦋n⦌ a t,Subtype.ext ht⟩

theorem orderNerve_positive_representation (z : RealizationModel (nerve P)) :
    ∃ (a : (nerve P).N) (t : SimplexWeight ⦋a.dim⦌), (∀ i, t.weights i ≠ 0) ∧
      realizationModelMk (nerve P) ⦋a.dim⦌ a.simplex t = z := by
  obtain ⟨r,rfl⟩ := Quot.mk_surjective z
  let d := realizationSupportDecomposition (nerve P) r
  let t := StdSimplex.map d.epi (simplexSupportWeights r.2.2)
  refine ⟨SSet.N.mk d.simplex.val d.simplex.property,t,?_,realizationNormalRaw_represents _ r⟩
  intro i
  obtain ⟨j,rfl⟩ := (SimplexCategory.epi_iff_surjective.mp d.isEpi) i
  apply Finsupp.mem_support_iff.mp
  change d.epi j ∈ (StdSimplex.map d.epi (simplexSupportWeights r.2.2)).weights.support
  rw [simplexMap_support]
  have hj : (simplexSupportWeights r.2.2).weights j ≠ 0 := by
    change r.2.2.weights (simplexSupportIncl r.2.2 j) ≠ 0
    exact Finsupp.mem_support_iff.mp (simplexSupportIncl_mem r.2.2 j)
  exact Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hj)

theorem orderNerveWeights_full_range (a : (nerve P).N) (t : SimplexWeight ⦋a.dim⦌)
    (ht : ∀ i, t.weights i ≠ 0) :
    ((t.map a.simplex.obj).weights.support : Set P) = Set.range a.simplex.obj := by
  rw [StdSimplex.weights_map,Finsupp.support_mapDomain_of_nonneg t.nonneg]
  ext x
  simp [ht]

theorem orderNerveWeights_injective : Function.Injective (orderNerveWeights P) := by
  intro x y h
  obtain ⟨a,t,ht,rfl⟩ := orderNerve_positive_representation P x
  obtain ⟨b,v,hv,rfl⟩ := orderNerve_positive_representation P y
  have hweight : t.map a.simplex.obj = v.map b.simplex.obj := congrArg Subtype.val h
  have hrange : Set.range a.simplex.obj = Set.range b.simplex.obj := by
    rw [← orderNerveWeights_full_range P a t ht,← orderNerveWeights_full_range P b v hv,hweight]
  have hab : a = b := SSet.N.subcomplex_injective
    (le_antisymm ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).mpr hrange.le)
      ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff _ _).mpr hrange.ge))
  subst b
  have hi := (PartialOrder.mem_nerve_nonDegenerate_iff_injective _).mp a.nonDegenerate
  congr 1
  apply StdSimplex.ext
  ext i
  have hwi := congrArg (fun w : StdSimplex ℝ P => w.weights (a.simplex.obj i)) hweight
  simpa only [StdSimplex.weights_map,Finsupp.mapDomain_apply_of_injective hi] using hwi

theorem orderNerveMap_injective {Q : Type u} [PartialOrder Q] (F : P ⥤ Q) (hF : Function.Injective F.obj) :
    Function.Injective (realizationModelMap (nerveMap F)) := by
  intro x y h
  apply orderNerveWeights_injective P
  apply Subtype.ext
  apply StdSimplex.ext
  ext p
  have he := congrArg (fun z => (orderNerveWeights Q z).val) h
  rw [orderNerveWeights_map,orderNerveWeights_map] at he
  have hp := congrArg (fun z : StdSimplex ℝ Q => z.weights (F.obj p)) he
  simpa only [StdSimplex.weights_map,Finsupp.mapDomain_apply_of_injective hF] using hp

def orderNerveWeightsHomeomorph [Finite P] : RealizationModel (nerve P) ≃ₜ orderChainWeightSpace P := by
  let : SSet.Finite (nerve P) := finiteOrderNerve_finite P
  let : CompactSpace (RealizationModel (nerve P)) := realizationModel_compactSpace_of_finite (nerve P)
  let : T2Space (StdSimplex ℝ P) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ P).t2Space
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (orderNerveWeights P) ⟨orderNerveWeights_injective P,orderNerveWeights_surjective P⟩)
    (orderNerveWeights P).continuous

theorem orderChainWeightSpace_restrict [Finite P] {Y : Type*} [TopologicalSpace Y]
    (S : Set P) (f : C(Y,orderChainWeightSpace P))
    (h : ∀ y : Y, ∀ p ∈ (f y).val.weights.support, p ∈ S) :
    ∃ g : C(Y,orderChainWeightSpace S), ∀ y, (g y).val.map Subtype.val = (f y).val := by
  let : T2Space (StdSimplex ℝ P) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ P).t2Space
  let push := StdSimplex.map (R := ℝ) (Subtype.val : S → P)
  have hweight (s : StdSimplex ℝ S) (p : S) : (push s).weights p.val = s.weights p := by
    simp only [push,StdSimplex.weights_map,Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  have hinj : Function.Injective push := by
    intro s t he
    apply StdSimplex.ext
    ext p
    simpa only [hweight] using congrArg (fun z : StdSimplex ℝ P => z.weights p.val) he
  have hembed : IsEmbedding push :=
    ((StdSimplex.continuous_map ℝ (Subtype.val : S → P)).isClosedEmbedding hinj).isEmbedding
  have hpre (y : Y) : ∃ s : orderChainWeightSpace S, push s.val = (f y).val := by
    obtain ⟨s,hs⟩ := (StdSimplex.mem_range_map_iff (Subtype.val : S → P) (f y).val).mpr (by
      intro p hp
      apply Finsupp.notMem_support_iff.mp
      exact fun hm => hp ⟨⟨p,h y p hm⟩,rfl⟩)
    refine ⟨⟨s,?_⟩,hs⟩
    intro a ha b hb
    have hn (p : S) (hp : p ∈ s.weights.support) : p.val ∈ (f y).val.weights.support := by
      apply Finsupp.mem_support_iff.mpr
      rw [← hs,hweight]
      exact Finsupp.mem_support_iff.mp hp
    exact (f y).property a.val (hn a ha) b.val (hn b hb)
  choose g hg using hpre
  have hc : Continuous (fun y => (g y).val) := by
    apply hembed.continuous_iff.mpr
    rw [show (push ∘ fun y => (g y).val) = Subtype.val ∘ f from funext hg]
    exact continuous_subtype_val.comp f.continuous
  exact ⟨⟨g,by simpa only [Subtype.coe_eta] using hc.subtype_mk (fun y => (g y).property)⟩,hg⟩

end Novikov
