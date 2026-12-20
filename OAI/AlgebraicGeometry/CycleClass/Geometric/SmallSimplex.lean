module

public import OAI.Geometry.Foundations.ConvexStdSimplexMetric
public import OAI.AlgebraicTopology.DeRham.Comparison.SmallSingularSet
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.SmallSimplex.Cycles

noncomputable section

open _root_.CategoryTheory
open scoped Simplicial

variable {X : TopCat.{0}} {ι : Type} (U : ι → Set X)
    (hopen : ∀ i, IsOpen (U i)) (hcover : ∀ x : X, ∃ i, x ∈ U i)

include hopen hcover

theorem singularSimplex_lebesgueNumber {n : ℕ}
    (σ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ ε > 0, ∀ x : Convexity.StdSimplex ℝ (Fin (n + 1)),
      ∃ i, Metric.ball x ε ⊆ σ ⁻¹' U i := by
  have hpull : ∀ i, IsOpen (σ ⁻¹' U i) :=
    fun i ↦ (hopen i).preimage σ.continuous
  have hpullcover : (Set.univ : Set (Convexity.StdSimplex ℝ (Fin (n + 1)))) ⊆
      ⋃ i, σ ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := hcover (σ x)
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨ε, hε, hsmall⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ hpull hpullcover
  exact ⟨ε, hε, fun x ↦ hsmall x (Set.mem_univ x)⟩

theorem singularSimplex_small_subsimplices {n : ℕ}
    (σ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ ε > 0, ∀ (m : ℕ) (τ : C(Convexity.StdSimplex ℝ (Fin (m + 1)),
      Convexity.StdSimplex ℝ (Fin (n + 1)))),
      (∀ a b, dist (τ a) (τ b) < ε) →
      ∃ i, Set.range (σ.comp τ) ⊆ U i := by
  obtain ⟨ε, hε, hball⟩ := singularSimplex_lebesgueNumber U hopen hcover σ
  refine ⟨ε, hε, ?_⟩
  intro m τ hτ
  let a : Convexity.StdSimplex ℝ (Fin (m + 1)) := Convexity.StdSimplex.single 0
  obtain ⟨i, hi⟩ := hball (τ a)
  refine ⟨i, ?_⟩
  rintro _ ⟨b, rfl⟩
  exact hi (hτ b a)

theorem singularSimplices_uniform_smallness {n : ℕ}
    (s : Finset C(Convexity.StdSimplex ℝ (Fin (n + 1)), X)) :
    ∃ ε > 0, ∀ σ ∈ s, ∀ (m : ℕ)
      (τ : C(Convexity.StdSimplex ℝ (Fin (m + 1)), Convexity.StdSimplex ℝ (Fin (n + 1)))),
      (∀ a b, dist (τ a) (τ b) < ε) →
      ∃ i, Set.range (σ.comp τ) ⊆ U i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨1, zero_lt_one, ?_⟩
      intro σ hσ
      exact (Finset.notMem_empty σ hσ).elim
  | @insert σ s _ ih =>
      obtain ⟨δ, hδ, hσ⟩ := singularSimplex_small_subsimplices U hopen hcover σ
      obtain ⟨ε, hε, hs⟩ := ih
      refine ⟨min δ ε, lt_min hδ hε, ?_⟩
      intro ψ hψ m τ hτ
      rcases Finset.mem_insert.mp hψ with rfl | hψ
      · exact hσ m τ (fun a b ↦ (hτ a b).trans_le (min_le_left δ ε))
      · exact hs ψ hψ m τ (fun a b ↦ (hτ a b).trans_le (min_le_right δ ε))

theorem singularSimplices_geometric_smallness {n : ℕ}
    (s : Finset C(Convexity.StdSimplex ℝ (Fin (n + 1)), X))
    {r : ℝ} (hr : r < 1) :
    ∃ N : ℕ, ∀ σ ∈ s, ∀ (m : ℕ)
      (τ : C(Convexity.StdSimplex ℝ (Fin (m + 1)), Convexity.StdSimplex ℝ (Fin (n + 1)))),
      (∀ a b, dist (τ a) (τ b) ≤ r ^ N) →
      ∃ i, Set.range (σ.comp τ) ⊆ U i := by
  obtain ⟨ε, hε, hsmall⟩ := singularSimplices_uniform_smallness U hopen hcover s
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hr
  refine ⟨N, ?_⟩
  intro σ hσ m τ hτ
  exact hsmall σ hσ m τ (fun a b ↦ (hτ a b).trans_lt hN)

omit hopen hcover in

def smallSingularSimplexOfRange {n : ℕ}
    (σ : C(Convexity.StdSimplex ℝ (Fin (n + 1)), X))
    (hσ : ∃ i, Set.range σ ⊆ U i) :
    AlgebraicTopology.DeRham.Comparison.CechCoverRows.SmallSingularSimplex X U n :=
  ⟨(X.toSSetObjEquiv (.op ⦋n⦌)).symm σ, by
    simpa only [Equiv.apply_symm_apply] using hσ⟩

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.SmallSimplex.Cycles
