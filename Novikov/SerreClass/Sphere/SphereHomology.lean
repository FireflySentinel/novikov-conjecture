module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import OAI.Topology.LocalHomology

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open OAI.Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains OAI.Topology.LocalHomology

namespace Novikov.Serre

theorem subsingleton_homology_sphere (R : Type) [CommRing R] (m k : ℕ) (hk : k + 1 ≠ m + 1) :
    Subsingleton (Homology R (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) (k + 1)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 2))) = (m + 1) + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set S := sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1
  obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one : S.Nonempty)
  set x : S := ⟨v, hv⟩ with hx
  set f := stereographic' (m + 1) x with hf
  have hc : ContractibleSpace ({x}ᶜ : Set S) := by
    have h : ({x}ᶜ : Set S) ≃ₜ EuclideanSpace ℝ (Fin (m + 1)) :=
      ((Homeomorph.setCongr (by rw [show f.source = {x}ᶜ from stereographic'_source ..])).trans
        f.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr (show f.target = univ from stereographic'_target ..)).trans
        (Homeomorph.Set.univ _))
    exact h.contractibleSpace
  have charts : HasCharts S (m + 1) := fun y => by
    set g := stereographic' (m + 1) (-y) with hg
    have hy : y ∈ g.source := by
      rw [stereographic'_source]
      exact ne_neg_of_mem_unit_sphere ℝ y
    set i : (Fin (m + 1) → ℝ) ≃ₜ EuclideanSpace ℝ (Fin (m + 1)) :=
      (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toHomeomorph with hi
    set e := i.toOpenPartialHomeomorph.trans g.symm with he
    have hs : e.source = univ := by
      refine eq_univ_of_forall fun w => ⟨trivial, ?_⟩
      change i w ∈ g.target
      rw [stereographic'_target]
      trivial
    refine ⟨⟨⟨e, ?_⟩, e.isOpenEmbedding hs⟩, i.symm (g y), ?_⟩
    · exact (e.isOpenEmbedding hs).continuous
    · change g.symm (i (i.symm (g y))) = y
      rw [i.apply_symm_apply, g.left_inv hy]
  have h₁ := Relative.bijective_projection R ({x}ᶜ : Set S) k
  have h₂ := HomologyWithSupport.subsingleton_off_dimension R charts x (k + 1) hk
  exact h₁.injective.subsingleton

end Novikov.Serre
