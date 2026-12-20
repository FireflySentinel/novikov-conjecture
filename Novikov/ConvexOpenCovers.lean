module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open scoped Classical Topology

namespace Novikov

universe u v

lemma predicate_finite_union_of_intersections {X : Type u} {ι : Type v}
    (P Q : Set X → Prop) (hQ : ∀ A B, Q A → Q B → Q (A∩B)) (hP : ∀ A, Q A → P A)
    (hEmpty : P ∅) (hUnion : ∀ A B, P A → P B → P (A∩B) → P (A∪B)) (F : Finset ι)
    (U : ι → Set X) (hU : ∀ i ∈ F, Q (U i)) : P (⋃ i ∈ F, U i) := by
  classical
  induction F using Finset.induction_on generalizing U with
  | empty => simpa using hEmpty
  | insert i F hi IH =>
    rw [Finset.set_biUnion_insert]
    have hF : ∀ j ∈ F, Q (U j) := fun j hj => hU j (Finset.mem_insert_of_mem hj)
    have hQi : Q (U i) := hU i (Finset.mem_insert_self i F)
    refine hUnion _ _ (hP _ hQi) (IH U hF) ?_
    simp only [Set.inter_iUnion]
    exact IH (fun j => U i ∩ U j) (fun j hj => hQ _ _ hQi (hF j hj))

section NormedSpace

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def BoundedConvexOpen (U : Set E) : Prop := IsOpen U ∧ Convex ℝ U ∧ Bornology.IsBounded U

theorem boundedConvexOpen_inter {U V : Set E} (hU : BoundedConvexOpen U) (hV : BoundedConvexOpen V) : BoundedConvexOpen (U∩V) :=
  ⟨hU.1.inter hV.1,hU.2.1.inter hV.2.1,hU.2.2.subset Set.inter_subset_left⟩

theorem open_union_boundedConvexOpen (W : Set E) (hW : IsOpen W) :
    W = ⋃ U : {U : Set E // BoundedConvexOpen U ∧ U ⊆ W}, U.1 := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hW x hx
    let U : {U : Set E // BoundedConvexOpen U ∧ U ⊆ W} :=
      ⟨Metric.ball x r,⟨Metric.isOpen_ball,convex_ball _ _,Metric.isBounded_ball⟩,hball⟩
    exact Set.mem_iUnion.mpr ⟨U,Metric.mem_ball_self hr⟩
  · intro x hx
    obtain ⟨U,hU⟩ := Set.mem_iUnion.mp hx
    exact U.2.2 hU

end NormedSpace

end Novikov
