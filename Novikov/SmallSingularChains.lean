module

public import Novikov.BarycentricIteration
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

@[expose] public section

noncomputable section

open CategoryTheory Topology Convexity Opposite
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u v

def singularSimplexRange (X : TopCat.{u}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) : Set X :=
  Set.range (X.toSSetObjEquiv (op ⦋n⦌) s)

def IsSmallSingularSimplex {X : TopCat.{u}} {ι : Type v} (U : ι → Set X) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) : Prop :=
  ∃ i, singularSimplexRange X n s ⊆ U i

lemma freeSimplicialMap_eq_mapDomain {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) (c : freeSimplicialChain S n) :
    freeSimplicialMap f n c = c.mapDomain (f.app (op ⦋n⦌)) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [map_zero,Finsupp.mapDomain_zero]
  | add x y hx hy => rw [map_add,Finsupp.mapDomain_add,hx,hy]
  | single x a => rw [freeSimplicialMap_single,Finsupp.mapDomain_single]

lemma freeSimplicialMap_support {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) (c : freeSimplicialChain S n) (y : T _⦋n⦌)
    (hy : y ∈ (freeSimplicialMap f n c).support) :
    ∃ x ∈ c.support, f.app _ x = y := by
  rw [freeSimplicialMap_eq_mapDomain] at hy
  exact Finset.mem_image.mp (Finsupp.mapDomain_support hy)

lemma tupleAffineSimplex_coordinateBounds {I : Type u} [Finite I] (n : ℕ)
    (x : Fin (n+1) → StdSimplex ℝ I) (t : SimplexWeight ⦋n⦌) (v : I) (lo hi : ℝ)
    (h : ∀ i : Fin (n+1), lo ≤ (x i).weights v ∧ (x i).weights v ≤ hi) :
    lo ≤ (tupleAffineSimplex ⦋n⦌ x t).weights v ∧ (tupleAffineSimplex ⦋n⦌ x t).weights v ≤ hi := by
  change lo ≤ (t.iConvexComb x).weights v ∧ (t.iConvexComb x).weights v ≤ hi
  rw [tupleSimplex_weights]
  have hsum : ∑ i, t.weights i = 1 := by
    have he := t.total
    rwa [Finsupp.sum_fintype _ _ (by simp)] at he
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i => fun _ =>
    mul_le_mul_of_nonneg_left (h i).1 (t.weights_nonneg i))
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i => fun _ =>
    mul_le_mul_of_nonneg_left (h i).2 (t.weights_nonneg i))
  rw [←Finset.sum_mul,hsum,one_mul] at hl hh
  exact ⟨hl,hh⟩

lemma tupleAffineSimplex_coordinateDist {I : Type u} [Finite I] (n : ℕ)
    (x : (tupleSimplicial (StdSimplex ℝ I)) _⦋n⦌) (D : ℝ) (hD : tupleCoordinateSpread x D)
    (j : Fin (n+1)) (t : SimplexWeight ⦋n⦌) (v : I) :
    |(tupleAffineSimplex ⦋n⦌ x t).weights v - (x j).weights v| ≤ D := by
  have h (i : Fin (n+1)) : (x j).weights v-D ≤ (x i).weights v ∧ (x i).weights v ≤ (x j).weights v+D := by
    have he := hD i j v
    rw [abs_le] at he
    constructor <;> linarith
  have he := tupleAffineSimplex_coordinateBounds n x t v _ _ h
  rw [abs_le]
  constructor <;> linarith

lemma subdivisionVertices_spread (n : ℕ) : tupleCoordinateSpread (subdivisionVertices.{u} n) 1 := by
  intro i j v
  have hi := (subdivisionVertices.{u} n i).weights_nonneg v
  have hi' := (subdivisionVertices.{u} n i).weights_apply_le_one v
  have hj := (subdivisionVertices.{u} n j).weights_nonneg v
  have hj' := (subdivisionVertices.{u} n j).weights_apply_le_one v
  rw [abs_le]
  constructor <;> linarith

lemma singularSubdivisionIterate_small_single {X : TopCat.{u}} {ι : Type v} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i) (n : ℕ)
    (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ s' ∈ (singularSubdivisionIterate X n k (Finsupp.single s 1)).support,
      IsSmallSingularSimplex U n s' := by
  let D := subdivisionDomain.{u} n
  let e : D → subdivisionVertex.{u} n → ℝ := fun t => t.weights
  let p := subdivisionGeneratorMap X n s
  have he := StdSimplex.isEmbedding_toFun_comp_weights ℝ (subdivisionVertex.{u} n)
  have hV (i : ι) : ∃ V : Set (subdivisionVertex.{u} n → ℝ), IsOpen V ∧ e ⁻¹' V = p ⁻¹' U i :=
    he.isInducing.isOpen_iff.mp ((hU i).preimage p.hom.continuous)
  choose V hV hVe using hV
  have hK : IsCompact (Set.range e) := isCompact_range he.continuous
  have hcovV : Set.range e ⊆ ⋃ i, V i := by
    rintro _ ⟨t,rfl⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ (p t)))
    apply Set.mem_iUnion.mpr
    refine ⟨i,?_⟩
    change t ∈ e ⁻¹' V i
    rw [hVe]
    exact hi
  obtain ⟨δ,hδ,hleb⟩ := lebesgue_number_lemma_of_metric hK hV hcovV
  let ρ : ℝ := n/(n+1)
  have hρ0 : 0≤ρ := by dsimp [ρ]; positivity
  have hρ : ρ<1 := by
    dsimp [ρ]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨K,hKδ⟩ := exists_pow_lt_of_lt_one hδ hρ
  refine ⟨K,?_⟩
  intro k hk s' hs'
  have hpow : ρ^k < δ := (pow_le_pow_of_le_one hρ0 hρ.le hk).trans_lt hKδ
  rw [singularSubdivisionIterate_single] at hs'
  obtain ⟨z,hz,hs'eq⟩ := freeSimplicialMap_support _ _ _ _ hs'
  obtain ⟨y,hy,hzeq⟩ := freeSimplicialMap_support _ _ _ _ hz
  have hmesh := tupleSubdivisionIterate_mesh n k (subdivisionVertices.{u} n) 1 zero_le_one
    (subdivisionVertices_spread n) y hy
  rw [mul_one] at hmesh
  obtain ⟨i,hi⟩ := hleb (e (y 0)) ⟨y 0,rfl⟩
  refine ⟨i,?_⟩
  rintro _ ⟨t,rfl⟩
  have ht : e (tupleAffineSimplex ⦋n⦌ y t) ∈ Metric.ball (e (y 0)) δ := by
    rw [Metric.mem_ball]
    apply lt_of_le_of_lt _ hpow
    apply (dist_pi_le_iff (by positivity : 0≤ρ^k)).mpr
    intro v
    rw [Real.dist_eq]
    exact tupleAffineSimplex_coordinateDist n y (ρ^k) hmesh 0 t v
  have hmem : tupleAffineSimplex ⦋n⦌ y t ∈ e ⁻¹' V i := hi ht
  rw [hVe] at hmem
  rw [←hs'eq,←hzeq]
  change p (((TopCat.of D).toSSetObjEquiv (op ⦋n⦌)) ((tupleAffineToSingular (subdivisionVertex.{u} n)).app _ y) t) ∈ U i
  rw [tupleAffineToSingular_apply_equiv]
  exact hmem

theorem singularSubdivisionIterate_small_chain {X : TopCat.{u}} {ι : Type v} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcov : (Set.univ : Set X) ⊆ ⋃ i, U i) (n : ℕ)
    (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ s' ∈ (singularSubdivisionIterate X n k c).support, IsSmallSingularSimplex U n s' := by
  have h (s : c.support) := singularSubdivisionIterate_small_single U hU hcov n s.1
  choose K hK using h
  let Kmax := Finset.univ.sup K
  refine ⟨Kmax,?_⟩
  intro k hk s' hs'
  have hc : ∑ s ∈ c.support, Finsupp.single s (c s) = c := Finsupp.sum_single _
  rw [←hc,map_sum,Finsupp.mem_support_iff,Finsupp.finsetSum_apply] at hs'
  have he : ∃ s ∈ c.support, (singularSubdivisionIterate X n k (Finsupp.single s (c s))) s' ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hs' (Finset.sum_eq_zero hn)
  obtain ⟨s,hs,he⟩ := he
  have hm : (c s) • Finsupp.single s (1 : ℚ) = Finsupp.single s (c s) := by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [←hm,map_smul,Finsupp.smul_apply,smul_eq_mul] at he
  exact hK ⟨s,hs⟩ k ((Finset.le_sup (Finset.mem_univ ⟨s,hs⟩)).trans hk) s'
    (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul he))

lemma singularSimplex_face_range_subset (X : TopCat.{u}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n+1⦌) (i : Fin (n+2)) :
    singularSimplexRange X n ((TopCat.toSSet.obj X).δ i s) ⊆ singularSimplexRange X (n+1) s := by
  rintro _ ⟨t,rfl⟩
  exact ⟨StdSimplex.map (SimplexCategory.δ i) t, (TopCat.toSSetObjEquiv_δ_apply s i t).symm⟩

lemma subdivisionGeneratorMap_range_subset (X : TopCat.{u}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    Set.range (subdivisionGeneratorMap X n s) ⊆ singularSimplexRange X n s := by
  rintro _ ⟨t,rfl⟩
  exact ⟨StdSimplex.map ULift.down t,rfl⟩

lemma singularSubdivisionChain_single_support_range (X : TopCat.{u}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) (a : ℚ)
    (t : (TopCat.toSSet.obj X) _⦋n⦌) (ht : t ∈ (singularSubdivisionChain X n (Finsupp.single s a)).support) :
    singularSimplexRange X n t ⊆ singularSimplexRange X n s := by
  rw [singularSubdivisionChain_single,Finsupp.mem_support_iff,Finsupp.smul_apply,smul_eq_mul] at ht
  obtain ⟨z,hz,rfl⟩ := freeSimplicialMap_support _ _ _ _ (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul ht))
  rintro _ ⟨v,rfl⟩
  exact subdivisionGeneratorMap_range_subset X n s ⟨((TopCat.of (subdivisionDomain.{u} n)).toSSetObjEquiv _ z) v,rfl⟩

lemma singularSubdivisionHomotopyChain_single_support_range (X : TopCat.{u}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) (a : ℚ)
    (t : (TopCat.toSSet.obj X) _⦋n+1⦌) (ht : t ∈ (singularSubdivisionHomotopyChain X n (Finsupp.single s a)).support) :
    singularSimplexRange X (n+1) t ⊆ singularSimplexRange X n s := by
  rw [singularSubdivisionHomotopyChain_single,Finsupp.mem_support_iff,Finsupp.smul_apply,smul_eq_mul] at ht
  obtain ⟨z,hz,rfl⟩ := freeSimplicialMap_support _ _ _ _ (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul ht))
  rintro _ ⟨v,rfl⟩
  exact subdivisionGeneratorMap_range_subset X n s ⟨((TopCat.of (subdivisionDomain.{u} n)).toSSetObjEquiv _ z) v,rfl⟩

end Novikov
