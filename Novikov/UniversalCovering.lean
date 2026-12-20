module

public import Novikov.UniversalBundle
public import Novikov.OrderedSimplexDistribution

@[expose] public section

noncomputable section

open CategoryTheory Opposite Convexity Topology
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

def tuplePowerDistributionRaw {A : Type u} (k : ℕ) (r : RealizationRaw (tupleSimplicial A)) : StdSimplex ℝ A :=
  (minSimplexPower r.2.2 k).map r.2.1

lemma tuplePowerDistributionRaw_relation {A : Type u} (k : ℕ) {x y : RealizationRaw (tupleSimplicial A)}
    (h : RealizationRelation (tupleSimplicial A) x y) :
    tuplePowerDistributionRaw k x = tuplePowerDistributionRaw k y := by
  cases h with
  | step f x t =>
    change (minSimplexPower t k).map (x ∘ ⇑f) = (minSimplexPower (StdSimplex.map f t) k).map x
    calc
      _ = ((minSimplexPower t k).map (⇑f)).map x := StdSimplex.map_comp _ _ _
      _ = _ := congrArg (StdSimplex.map x) (minSimplexPower_map (⇑f) f.toOrderHom.monotone t k)

def tuplePowerDistribution {A : Type u} (k : ℕ) :
    RealizationModel (tupleSimplicial A) → StdSimplex ℝ A :=
  Quot.lift (tuplePowerDistributionRaw k) (fun _ _ => tuplePowerDistributionRaw_relation k)

lemma tuplePowerDistribution_continuous {A : Type u} (k : ℕ) :
    Continuous (tuplePowerDistribution (A := A) k) := by
  apply isQuotientMap_quot_mk.continuous_iff.mpr
  change Continuous (fun r : Σ n : SimplexCategory, Σ _ : (tupleSimplicial A).obj (op n), SimplexWeight n => tuplePowerDistributionRaw k r)
  rw [continuous_sigma_iff]
  intro n
  rw [continuous_sigma_iff]
  intro x
  change Continuous (fun t : SimplexWeight n => (minSimplexPower t k).map x)
  exact (StdSimplex.continuous_map ℝ x).comp (continuous_minSimplexPower (I := Fin (n.len+1)) k)

lemma tuplePowerDistribution_concentration {A : Type u} (z : RealizationModel (tupleSimplicial A)) :
    ∃ (g : A) (k : ℕ), (1/2 : ℝ) < (tuplePowerDistribution k z).weights g := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  obtain ⟨i,k,h⟩ := minSimplexPower_concentration t
  refine ⟨x i,k,h.trans_le ?_⟩
  exact simplexMap_weight_ge x (minSimplexPower t k) i

lemma tuplePowerDistribution_translate {G : Type u} [Group G] (g : G) (k : ℕ) (z : UniversalGroupSpace G) :
    tuplePowerDistribution k (g • z) = (tuplePowerDistribution k z).map (fun x => x * g⁻¹) := by
  obtain ⟨⟨n,x,t⟩,rfl⟩ := Quot.mk_surjective z
  change (minSimplexPower t k).map ((fun x : G => x * g⁻¹) ∘ x) =
    ((minSimplexPower t k).map x).map (fun x : G => x * g⁻¹)
  exact StdSimplex.map_comp _ _ _

lemma simplex_one_half_unique {A : Type u} (t : StdSimplex ℝ A) (a b : A)
    (ha : (1/2 : ℝ) < t.weights a) (hb : (1/2 : ℝ) < t.weights b) : a = b := by
  by_contra hab
  have ha' : a ∈ t.weights.support := Finsupp.mem_support_iff.mpr (by linarith)
  have hb' : b ∈ t.weights.support := Finsupp.mem_support_iff.mpr (by linarith)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (s := {a,b}) (t := t.weights.support)
    (fun i hi => by
      rcases Finset.mem_insert.mp hi with rfl|hi
      · exact ha'
      · rw [Finset.mem_singleton] at hi
        subst i
        exact hb')
    (fun i _ _ => t.weights_nonneg i)
  rw [Finset.sum_pair hab] at hsum
  change t.weights a + t.weights b ≤ t.weights.sum (fun _ r => r) at hsum
  rw [t.total] at hsum
  linarith

theorem universalGroupProjection_disjoint {G : Type u} [Group G] (z : UniversalGroupSpace G) :
    ∃ U ∈ 𝓝 z, ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1 := by
  obtain ⟨a,k,ha⟩ := tuplePowerDistribution_concentration z
  let U : Set (UniversalGroupSpace G) := {w | (1/2 : ℝ) < (tuplePowerDistribution k w).weights a}
  have hU : IsOpen U := isOpen_lt continuous_const
    ((StdSimplex.continuous_weights_apply ℝ a).comp (tuplePowerDistribution_continuous k))
  refine ⟨U,hU.mem_nhds ha,?_⟩
  intro g hg
  obtain ⟨w,⟨v,hv,rfl⟩,hw⟩ := hg
  change (1/2 : ℝ) < (tuplePowerDistribution k v).weights a at hv
  change (1/2 : ℝ) < (tuplePowerDistribution k (g • v)).weights a at hw
  rw [tuplePowerDistribution_translate] at hw
  have hinj : Function.Injective (fun x : G => x*g⁻¹) := fun _ _ h => mul_right_cancel h
  have hwt : ((tuplePowerDistribution k v).map (fun x : G => x*g⁻¹)).weights a =
      (tuplePowerDistribution k v).weights (a*g) := by
    rw [StdSimplex.weights_map]
    calc
      _ = Finsupp.mapDomain (fun x : G => x*g⁻¹) (tuplePowerDistribution k v).weights ((a*g)*g⁻¹) := by
        rw [mul_inv_cancel_right]
      _ = _ := Finsupp.mapDomain_apply_of_injective hinj _ (a*g)
  rw [hwt] at hw
  have h := simplex_one_half_unique (tuplePowerDistribution k v) a (a*g) hv hw
  exact mul_left_cancel (show a*g = a*1 from h.symm.trans (mul_one a).symm)

theorem universalGroupProjection_isQuotientCoveringMap (G : Type u) [Group G] :
    IsQuotientCoveringMap (universalGroupProjection G) G where
  toIsQuotientMap := universalGroupProjection_quotientMap G
  toContinuousConstSMul := inferInstance
  apply_eq_iff_mem_orbit := universalGroupProjection_fiber _ _
  disjoint := universalGroupProjection_disjoint

theorem universalGroupProjection_isCoveringMap (G : Type u) [Group G] :
    IsCoveringMap (universalGroupProjection G) :=
  (universalGroupProjection_isQuotientCoveringMap G).isCoveringMap

end Novikov
