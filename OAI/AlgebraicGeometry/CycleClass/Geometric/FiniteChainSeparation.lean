module

public import OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeChainSupport
public import Mathlib.Topology.Sets.Opens

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.FiniteChainSeparation

noncomputable section

open _root_.CategoryTheory
open scoped Simplicial

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Cycles

theorem singularSimplexImage_isCompact (X : TopCat.{0}) (n : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (.op ⦋n⦌)) :
    IsCompact (LocallyFiniteChains.Cycles.singularSimplexImage X n σ) :=
  isCompact_range (X.toSSetObjEquiv (.op ⦋n⦌) σ).continuous

def finiteChainImage (X : TopCat.{0}) (n : ℕ) (c : (LocalHomology.Cycles.integralSingularChains X).X n) :
    Set X :=
  ⋃ σ ∈ (LocallyFiniteCompact.Cycles.ordinarySingularChainCoefficients ℤ X n c).support,
    LocallyFiniteChains.Cycles.singularSimplexImage X n σ

theorem mem_finiteChainImage_iff (X : TopCat.{0}) (n : ℕ)
    (c : (LocalHomology.Cycles.integralSingularChains X).X n) (x : X) :
    x ∈ finiteChainImage X n c ↔
      ∃ σ, LocallyFiniteCompact.Cycles.ordinarySingularChainCoefficients ℤ X n c σ ≠ 0 ∧
        x ∈ LocallyFiniteChains.Cycles.singularSimplexImage X n σ := by
  simp [finiteChainImage, Finsupp.mem_support_iff]

theorem finiteChainImage_isCompact (X : TopCat.{0}) (n : ℕ)
    (c : (LocalHomology.Cycles.integralSingularChains X).X n) : IsCompact (finiteChainImage X n c) :=
  (LocallyFiniteCompact.Cycles.ordinarySingularChainCoefficients ℤ X n c).support.isCompact_biUnion
    (fun σ _ => singularSimplexImage_isCompact X n σ)

theorem finiteChainImage_isClosed (X : TopCat.{0}) [T2Space X] (n : ℕ)
    (c : (LocalHomology.Cycles.integralSingularChains X).X n) : IsClosed (finiteChainImage X n c) :=
  (finiteChainImage_isCompact X n c).isClosed

theorem exists_open_avoided_by_chain (X : TopCat.{0}) [T2Space X] (x : X) (n : ℕ)
    (c : (LocalHomology.Cycles.integralSingularChains X).X n)
    (hc : ∀ σ, LocallyFiniteCompact.Cycles.ordinarySingularChainCoefficients ℤ X n c σ ≠ 0 →
      x ∉ LocallyFiniteChains.Cycles.singularSimplexImage X n σ) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧
      ∀ σ, LocallyFiniteCompact.Cycles.ordinarySingularChainCoefficients ℤ X n c σ ≠ 0 →
        LocallyFiniteChains.Cycles.singularSimplexImage X n σ ⊆ (U : Set X)ᶜ := by
  refine ⟨⟨(finiteChainImage X n c)ᶜ, (finiteChainImage_isClosed X n c).isOpen_compl⟩,
    ?_, ?_⟩
  · change x ∉ finiteChainImage X n c
    intro hx
    obtain ⟨σ, hσ, hxσ⟩ := (mem_finiteChainImage_iff X n c x).mp hx
    exact hc σ hσ hxσ
  · intro σ hσ y hy
    change y ∈ (finiteChainImage X n c)ᶜᶜ
    rw [compl_compl]
    exact (mem_finiteChainImage_iff X n c y).mpr ⟨σ, hσ, hy⟩

theorem exists_open_avoided_by_chain_within (X : TopCat.{0}) [T2Space X]
    (x : X) (n : ℕ) (c : (LocalHomology.Cycles.integralSingularChains X).X n)
    (hc : ∀ σ, LocallyFiniteCompact.Cycles.ordinarySingularChainCoefficients ℤ X n c σ ≠ 0 →
      x ∉ LocallyFiniteChains.Cycles.singularSimplexImage X n σ)
    (V : TopologicalSpace.Opens X) (hxV : x ∈ V) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ U ≤ V ∧
      ∀ σ, LocallyFiniteCompact.Cycles.ordinarySingularChainCoefficients ℤ X n c σ ≠ 0 →
        LocallyFiniteChains.Cycles.singularSimplexImage X n σ ⊆ (U : Set X)ᶜ := by
  obtain ⟨W, hxW, hW⟩ := exists_open_avoided_by_chain X x n c hc
  refine ⟨V ⊓ W, ⟨hxV, hxW⟩, inf_le_left, ?_⟩
  intro σ hσ y hy hyU
  exact hW σ hσ hy hyU.2

theorem relativeChainProjection_eq_zero_iff_avoids_point
    (X : TopCat.{0}) (x : X) (n : ℕ) (c : (LocalHomology.Cycles.integralSingularChains X).X n) :
    (LocalHomology.Cycles.relativeChainProjection X ({x}ᶜ : Set X)).f n c = 0 ↔
      ∀ σ, LocallyFiniteCompact.Cycles.ordinarySingularChainCoefficients ℤ X n c σ ≠ 0 →
        x ∉ LocallyFiniteChains.Cycles.singularSimplexImage X n σ := by
  simpa only [Set.subset_compl_singleton_iff] using
    (RelativeChainSupport.Cycles.relativeChainProjection_eq_zero_iff_supported X ({x}ᶜ : Set X) n c)

theorem exists_open_relative_projection_eq_zero (X : TopCat.{0}) [T2Space X]
    (x : X) (n : ℕ) (c : (LocalHomology.Cycles.integralSingularChains X).X n)
    (hc : (LocalHomology.Cycles.relativeChainProjection X ({x}ᶜ : Set X)).f n c = 0) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧
      (LocalHomology.Cycles.relativeChainProjection X (U : Set X)ᶜ).f n c = 0 := by
  obtain ⟨U, hxU, hU⟩ := exists_open_avoided_by_chain X x n c
    ((relativeChainProjection_eq_zero_iff_avoids_point X x n c).mp hc)
  exact ⟨U, hxU, RelativeChainSupport.Cycles.relativeChainProjection_eq_zero_of_supported X (U : Set X)ᶜ n c hU⟩

theorem exists_open_relative_projection_eq_zero_within (X : TopCat.{0}) [T2Space X]
    (x : X) (n : ℕ) (c : (LocalHomology.Cycles.integralSingularChains X).X n)
    (hc : (LocalHomology.Cycles.relativeChainProjection X ({x}ᶜ : Set X)).f n c = 0)
    (V : TopologicalSpace.Opens X) (hxV : x ∈ V) :
    ∃ U : TopologicalSpace.Opens X, x ∈ U ∧ U ≤ V ∧
      (LocalHomology.Cycles.relativeChainProjection X (U : Set X)ᶜ).f n c = 0 := by
  obtain ⟨U, hxU, hUV, hU⟩ := exists_open_avoided_by_chain_within X x n c
    ((relativeChainProjection_eq_zero_iff_avoids_point X x n c).mp hc) V hxV
  exact ⟨U, hxU, hUV, RelativeChainSupport.Cycles.relativeChainProjection_eq_zero_of_supported X (U : Set X)ᶜ n c hU⟩

end Cycles

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.FiniteChainSeparation
