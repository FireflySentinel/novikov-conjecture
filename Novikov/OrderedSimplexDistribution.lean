module

public import Novikov.ClassifyingSupport

@[expose] public section

noncomputable section

open Convexity Topology
open scoped Classical BigOperators

namespace Novikov

def minSimplexStep {I : Type*} [LinearOrder I] (s t : StdSimplex ℝ I) : StdSimplex ℝ I :=
  s.iConvexComb (fun i => t.map (min i))

def minSimplexPower {I : Type*} [LinearOrder I] (t : StdSimplex ℝ I) : ℕ → StdSimplex ℝ I
  | 0 => t
  | n+1 => minSimplexStep t (minSimplexPower t n)

lemma minSimplexStep_map {I J : Type*} [LinearOrder I] [LinearOrder J] (f : I → J) (hf : Monotone f)
    (s t : StdSimplex ℝ I) :
    (minSimplexStep s t).map f = minSimplexStep (s.map f) (t.map f) := by
  rw [minSimplexStep,minSimplexStep,Convexity.map_iConvexComb, iConvexComb_map]
  congr 1
  funext i
  change ((t.map (min i)).map f) = (t.map f).map (min (f i))
  rw [←StdSimplex.map_comp,←StdSimplex.map_comp]
  congr 1
  funext j
  exact hf.map_min

lemma minSimplexPower_map {I J : Type*} [LinearOrder I] [LinearOrder J] (f : I → J) (hf : Monotone f)
    (t : StdSimplex ℝ I) (n : ℕ) :
    (minSimplexPower t n).map f = minSimplexPower (t.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [minSimplexPower,minSimplexPower,minSimplexStep_map f hf,ih]

lemma minSimplexStep_weights {I : Type*} [LinearOrder I] [Fintype I] (s t : StdSimplex ℝ I) (j : I) :
    (minSimplexStep s t).weights j = ∑ i, s.weights i * ((t.map (min i)).weights j) := by
  rw [minSimplexStep,StdSimplex.weights_iConvexComb]
  simp only [Finsupp.sum_apply,Finsupp.smul_apply,smul_eq_mul]
  rw [Finsupp.sum_fintype _ _ (by simp)]

lemma continuous_minSimplexStep {I : Type*} [LinearOrder I] [Fintype I] :
    Continuous (fun p : StdSimplex ℝ I × StdSimplex ℝ I => minSimplexStep p.1 p.2) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  apply continuous_pi
  intro j
  change Continuous fun p : StdSimplex ℝ I × StdSimplex ℝ I => (minSimplexStep p.1 p.2).weights j
  simp only [minSimplexStep_weights]
  exact continuous_finsetSum _ (fun i _ =>
    ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst).mul
      ((StdSimplex.continuous_weights_apply ℝ j).comp ((StdSimplex.continuous_map ℝ (min i)).comp continuous_snd)))

lemma continuous_minSimplexPower {I : Type*} [LinearOrder I] [Fintype I] (n : ℕ) :
    Continuous (fun t : StdSimplex ℝ I => minSimplexPower t n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih =>
    change Continuous (fun t : StdSimplex ℝ I => minSimplexStep t (minSimplexPower t n))
    have hpair : Continuous (fun t : StdSimplex ℝ I => (t,minSimplexPower t n)) :=
      continuous_id.prodMk ih
    have ht : Continuous ((fun p : StdSimplex ℝ I × StdSimplex ℝ I => minSimplexStep p.1 p.2) ∘
      (fun t : StdSimplex ℝ I => (t,minSimplexPower t n))) :=
      Continuous.comp (continuous_minSimplexStep (I := I)) hpair
    exact ht

lemma minSimplexStep_bool_true (s t : StdSimplex ℝ Bool) :
    (minSimplexStep s t).weights true = s.weights true * t.weights true := by
  rw [minSimplexStep_weights,Fintype.sum_bool]
  have h₁ : min false = (fun _ : Bool => false) := by funext x; cases x <;> rfl
  have h₂ : min true = (id : Bool → Bool) := by funext x; cases x <;> rfl
  simp [h₁,h₂,StdSimplex.weights_single]

lemma minSimplexPower_bool_true (t : StdSimplex ℝ Bool) (n : ℕ) :
    (minSimplexPower t n).weights true = t.weights true ^ (n+1) := by
  induction n with
  | zero => simp [minSimplexPower]
  | succ n ih => rw [minSimplexPower,minSimplexStep_bool_true,ih,pow_succ' _ (n+1)]

lemma simplex_bool_false_add_true (t : StdSimplex ℝ Bool) : t.weights false + t.weights true = 1 := by
  have h := t.total
  rw [Finsupp.sum_fintype _ _ (by simp),Fintype.sum_bool] at h
  simpa only [add_comm] using h

lemma minSimplexStep_support {I : Type*} [LinearOrder I] [Fintype I] (s t : StdSimplex ℝ I) :
    (minSimplexStep s t).weights.support ⊆ s.weights.support ∪ t.weights.support := by
  intro j hj
  by_contra h
  simp only [Finset.mem_union,not_or,Finsupp.notMem_support_iff] at h
  rw [Finsupp.mem_support_iff,minSimplexStep_weights] at hj
  apply hj
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h' : i = j
  · simp [h',h.1]
  · have ht : (t.map (min i)).weights j = 0 := by
      rw [StdSimplex.weights_map,Finsupp.mapDomain_apply]
      apply Finset.sum_eq_zero
      intro k hk
      change Finsupp.single (min i k) (t.weights k) j = 0
      by_cases he : min i k = j
      · rw [he,Finsupp.single_eq_same]
        rcases min_cases i k with ⟨he',_⟩|⟨he',_⟩
        · exact (h' (he'.symm.trans he)).elim
        · rw [←he',he,h.2]
      · exact Finsupp.single_eq_of_ne (Ne.symm he)
    rw [ht,mul_zero]

lemma minSimplexPower_support {I : Type*} [LinearOrder I] [Fintype I] (t : StdSimplex ℝ I) (n : ℕ) :
    (minSimplexPower t n).weights.support ⊆ t.weights.support := by
  induction n with
  | zero => exact Finset.Subset.rfl
  | succ n ih =>
    exact (minSimplexStep_support t (minSimplexPower t n)).trans (Finset.union_subset Finset.Subset.rfl ih)

lemma simplexMap_weight_ge {I J : Type*} [Fintype I] (f : I → J) (t : StdSimplex ℝ I) (i : I) :
    t.weights i ≤ (t.map f).weights (f i) := by
  rw [StdSimplex.weights_map,Finsupp.mapDomain_apply,Finsupp.sum_fintype _ _ (by simp)]
  have h := Finset.single_le_sum (f := fun k => Finsupp.single (f k) (t.weights k) (f i))
    (fun k _ => by
      by_cases he : f k = f i
      · rw [he,Finsupp.single_eq_same]; exact t.weights_nonneg k
      · simp [Finsupp.single_eq_of_ne (Ne.symm he)]) (Finset.mem_univ i)
  simpa using h

lemma minSimplexPower_concentration {I : Type*} [LinearOrder I] [Fintype I] (t : StdSimplex ℝ I) :
    ∃ (m : I) (n : ℕ), (1/2 : ℝ) < (minSimplexPower t n).weights m := by
  let m := t.weights.support.min' t.support_weights_nonempty
  have hm : m ∈ t.weights.support := Finset.min'_mem _ _
  have hmle (i : I) (hi : i ∈ t.weights.support) : m ≤ i := Finset.min'_le _ _ hi
  let f : I → Bool := fun i => decide (m < i)
  have hf : Monotone f := by
    intro i j hij
    by_cases hi : m < i
    · have hj : m < j := hi.trans_le hij
      simp [f,hi,hj]
    · simp [f,hi]
  have hfalse (s : StdSimplex ℝ I) (hs : s.weights.support ⊆ t.weights.support) :
      (s.map f).weights false = s.weights m := by
    rw [StdSimplex.weights_map,Finsupp.mapDomain_apply,Finsupp.sum_fintype _ _ (by simp)]
    rw [Finset.sum_eq_single m]
    · simp [f]
    · intro i hi him
      by_cases his : i ∈ s.weights.support
      · have hmi : m < i := lt_of_le_of_ne (hmle i (hs his)) (Ne.symm him)
        simp [f,hmi]
      · simp [Finsupp.notMem_support_iff.mp his]
    · simp
  have hq : (t.map f).weights true < 1 := by
    have hpos : 0 < t.weights m := lt_of_le_of_ne (t.weights_nonneg _) (Finsupp.mem_support_iff.mp hm).symm
    have h := simplex_bool_false_add_true (t.map f)
    rw [hfalse t Finset.Subset.rfl] at h
    linarith
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show (0:ℝ)<1/2 by norm_num) hq
  refine ⟨m,k,?_⟩
  have h := simplex_bool_false_add_true ((minSimplexPower t k).map f)
  rw [hfalse _ (minSimplexPower_support t k),minSimplexPower_map f hf t k,minSimplexPower_bool_true] at h
  have hpow : (t.map f).weights true ^ (k+1) ≤ (t.map f).weights true ^ k := by
    rw [pow_succ]
    calc
      _ ≤ (t.map f).weights true ^ k * 1 := mul_le_mul_of_nonneg_left (StdSimplex.weights_apply_le_one _ _) (pow_nonneg ((t.map f).weights_nonneg true) _)
      _ = _ := mul_one _
  linarith

end Novikov
