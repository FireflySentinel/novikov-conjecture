module

public import Novikov.HomotopySphere.PontryaginThom

@[expose] public section

noncomputable section

open Set Function Topology
open scoped unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere

def cubeCollapse (n : ℕ) : C(Fin n → I, OnePoint (Fin n → ℝ)) :=
  ⟨extend (cubeEmbedding n) (fun x => (x : OnePoint (Fin n → ℝ))) fun _ => OnePoint.infty,
    continuous_extend_onePoint (isOpenEmbedding_cubeEmbedding n) continuous_id fun _ hK => hK⟩

theorem cubeCollapse_boundary {n : ℕ} {y : Fin n → I} (hy : y ∈ Cube.boundary (Fin n)) :
    cubeCollapse n y = OnePoint.infty := by
  change extend (cubeEmbedding n) (fun x => (x : OnePoint (Fin n → ℝ)))
    (fun _ => OnePoint.infty) y = OnePoint.infty
  refine extend_apply' _ _ _ ?_
  rintro ⟨x, rfl⟩
  obtain ⟨i, h | h⟩ := hy
  · have h' : unitInterval.sigmoid (x i) ∈ range unitInterval.sigmoid := mem_range_self _
    rw [unitInterval.range_sigmoid] at h'
    exact h'.1.ne' h
  · have h' : unitInterval.sigmoid (x i) ∈ range unitInterval.sigmoid := mem_range_self _
    rw [unitInterval.range_sigmoid] at h'
    exact h'.2.ne h

def sphereClass {n : ℕ} {X : Type*} [TopologicalSpace X] (f : C(OnePoint (Fin n → ℝ), X)) :
    HomotopyGroup.Pi n X (f OnePoint.infty) :=
  Quotient.mk _ ⟨f.comp (cubeCollapse n), fun _ hy => congrArg f (cubeCollapse_boundary hy)⟩

end Novikov.HomotopySphere
