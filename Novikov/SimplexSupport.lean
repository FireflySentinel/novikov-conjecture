module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finset.Sort

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity

namespace Novikov

abbrev SimplexWeight (n : SimplexCategory) := StdSimplex ℝ (Fin (n.len + 1))

def simplexSupportObj {n : SimplexCategory} (t : SimplexWeight n) : SimplexCategory :=
  SimplexCategory.mk (t.weights.support.card - 1)

lemma simplexSupport_card {n : SimplexCategory} (t : SimplexWeight n) :
    t.weights.support.card = (simplexSupportObj t).len + 1 := by
  have hn := Finset.card_pos.mpr t.support_weights_nonempty
  change t.weights.support.card = t.weights.support.card - 1 + 1
  omega

def simplexSupportOrderIso {n : SimplexCategory} (t : SimplexWeight n) :
    Fin ((simplexSupportObj t).len + 1) ≃o t.weights.support :=
  t.weights.support.orderIsoOfFin (simplexSupport_card t)

def simplexSupportIncl {n : SimplexCategory} (t : SimplexWeight n) : simplexSupportObj t ⟶ n :=
  SimplexCategory.Hom.mk ⟨fun i => (simplexSupportOrderIso t i).1,(simplexSupportOrderIso t).monotone⟩

lemma simplexSupportIncl_injective {n : SimplexCategory} (t : SimplexWeight n) :
    Function.Injective (simplexSupportIncl t) := by
  intro i j h
  exact (simplexSupportOrderIso t).injective (Subtype.ext h)

lemma simplexSupportIncl_mem {n : SimplexCategory} (t : SimplexWeight n) (i) :
    simplexSupportIncl t i ∈ t.weights.support := (simplexSupportOrderIso t i).2

lemma simplexSupportIncl_range {n : SimplexCategory} (t : SimplexWeight n) :
    Set.range (simplexSupportIncl t) = (t.weights.support : Set (Fin (n.len + 1))) := by
  ext i
  constructor
  · rintro ⟨j,rfl⟩
    exact simplexSupportIncl_mem t j
  · intro hi
    refine ⟨(simplexSupportOrderIso t).symm ⟨i,hi⟩,?_⟩
    exact congrArg Subtype.val ((simplexSupportOrderIso t).apply_symm_apply ⟨i,hi⟩)

def simplexSupportWeights {n : SimplexCategory} (t : SimplexWeight n) : SimplexWeight (simplexSupportObj t) where
  weights := Finsupp.comapDomain (simplexSupportIncl t) t.weights (simplexSupportIncl_injective t).injOn
  nonneg := fun i => t.weights_nonneg _
  total := by
    have h : Set.BijOn (simplexSupportIncl t) ((simplexSupportIncl t) ⁻¹' (t.weights.support : Set _))
        (t.weights.support : Set _) :=
      ⟨Set.mapsTo_preimage _ _,(simplexSupportIncl_injective t).injOn,by
        intro i hi
        obtain ⟨j,hj⟩ := (simplexSupportIncl_range t).symm ▸ hi
        exact ⟨j,show simplexSupportIncl t j ∈ (t.weights.support : Set _) by rw [hj]; exact hi,hj⟩⟩
    exact (Finsupp.sum_comapDomain _ _ (fun _ x => x) h).trans t.total

lemma simplexSupportWeights_map {n : SimplexCategory} (t : SimplexWeight n) :
    StdSimplex.map (simplexSupportIncl t) (simplexSupportWeights t) = t := by
  apply StdSimplex.ext
  change Finsupp.mapDomain (simplexSupportIncl t) (Finsupp.comapDomain _ _ _) = _
  apply Finsupp.mapDomain_comapDomain _ (simplexSupportIncl_injective t)
  rw [simplexSupportIncl_range]

lemma simplexMap_support {n m : SimplexCategory} (f : n ⟶ m) (t : SimplexWeight n) :
    (StdSimplex.map f t).weights.support = t.weights.support.image f :=
  Finsupp.support_mapDomain_of_nonneg t.nonneg f

def simplexSupportMap {n m : SimplexCategory} (f : n ⟶ m) (t : SimplexWeight n) :
    simplexSupportObj t ⟶ simplexSupportObj (StdSimplex.map f t) :=
  SimplexCategory.Hom.mk ⟨fun i => (simplexSupportOrderIso (StdSimplex.map f t)).symm
      ⟨f (simplexSupportIncl t i), by rw [simplexMap_support]; exact Finset.mem_image_of_mem f (simplexSupportIncl_mem t i)⟩,
    by
      intro i j hij
      apply (simplexSupportOrderIso (StdSimplex.map f t)).symm.monotone
      exact f.toOrderHom.monotone ((simplexSupportIncl t).toOrderHom.monotone hij)⟩

lemma simplexSupportMap_apply_comp {n m : SimplexCategory} (f : n ⟶ m) (t : SimplexWeight n) (i) :
    simplexSupportIncl (StdSimplex.map f t) (simplexSupportMap f t i) = f (simplexSupportIncl t i) := by
  change ((simplexSupportOrderIso (StdSimplex.map f t)) ((simplexSupportOrderIso (StdSimplex.map f t)).symm ⟨f (simplexSupportIncl t i),_⟩)).1 = _
  rw [OrderIso.apply_symm_apply]

lemma simplexSupportMap_comp {n m : SimplexCategory} (f : n ⟶ m) (t : SimplexWeight n) :
    simplexSupportMap f t ≫ simplexSupportIncl (StdSimplex.map f t) = simplexSupportIncl t ≫ f := by
  apply ConcreteCategory.hom_ext _ _
  intro i
  exact simplexSupportMap_apply_comp f t i

lemma simplexSupportMap_weights {n m : SimplexCategory} (f : n ⟶ m) (t : SimplexWeight n) :
    StdSimplex.map (simplexSupportMap f t) (simplexSupportWeights t) = simplexSupportWeights (StdSimplex.map f t) := by
  apply StdSimplex.ext
  apply Finsupp.mapDomain_injective (simplexSupportIncl_injective (StdSimplex.map f t))
  have h := congrArg StdSimplex.weights (simplexSupportWeights_map (StdSimplex.map f t))
  change (StdSimplex.map (simplexSupportIncl (StdSimplex.map f t)) (StdSimplex.map (simplexSupportMap f t) (simplexSupportWeights t))).weights =
    (StdSimplex.map (simplexSupportIncl (StdSimplex.map f t)) (simplexSupportWeights (StdSimplex.map f t))).weights
  rw [←StdSimplex.map_comp, simplexSupportWeights_map]
  have hf : (fun x => simplexSupportIncl (StdSimplex.map f t) (simplexSupportMap f t x)) =
      (fun x => f (simplexSupportIncl t x)) := by
    funext x
    exact simplexSupportMap_apply_comp f t x
  change (StdSimplex.map (fun x => simplexSupportIncl (StdSimplex.map f t) (simplexSupportMap f t x)) (simplexSupportWeights t)).weights = _
  rw [hf]
  change (StdSimplex.map ((⇑f) ∘ (⇑(simplexSupportIncl t))) (simplexSupportWeights t)).weights = _
  rw [StdSimplex.map_comp,simplexSupportWeights_map]

lemma simplexSupportMap_surjective {n m : SimplexCategory} (f : n ⟶ m) (t : SimplexWeight n) :
    Function.Surjective (simplexSupportMap f t) := by
  intro j
  have hj := simplexSupportIncl_mem (StdSimplex.map f t) j
  rw [simplexMap_support] at hj
  obtain ⟨i,hi,hij⟩ := Finset.mem_image.mp hj
  have hi' : i ∈ Set.range (simplexSupportIncl t) := (simplexSupportIncl_range t).symm ▸ hi
  obtain ⟨k,hk⟩ := hi'
  refine ⟨k,(simplexSupportIncl_injective (StdSimplex.map f t)) ?_⟩
  change (simplexSupportMap f t ≫ simplexSupportIncl (StdSimplex.map f t)) k = _
  rw [simplexSupportMap_comp]
  exact (congrArg f hk).trans hij

end Novikov
