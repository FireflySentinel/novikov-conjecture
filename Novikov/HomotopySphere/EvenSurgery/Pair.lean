module

public import Novikov.HomotopySphere.OddSurgery.SphereHomology
public import Novikov.HomotopySphere.Basic

@[expose] public section

noncomputable section

open Set Function Metric Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open OddSurgery (homologyHom prodFst sliceInjective injective_of_retraction
  exact_inclusion_projection subspace_surjective)

universe u

theorem subsingleton_homology_sphere {m j : ℕ} (h0 : 0 < j) (hj : j < m) :
    Subsingleton (Homology ℤ (HandleSphere (m + 1)) j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have : Subsingleton (Homology ℤ PUnit.{1} (i + 1)) := subsingleton_of_contractible ℤ i
  let s : C(HandleSphere (m + 1), PUnit.{1} × HandleSphere (m + 1)) :=
    (ContinuousMap.const _ PUnit.unit).prodMk (ContinuousMap.id _)
  let r : C(PUnit.{1} × HandleSphere (m + 1), HandleSphere (m + 1)) :=
    ⟨Prod.snd, continuous_snd⟩
  have hs := injective_of_retraction s r (ContinuousMap.Homotopic.refl _) (i + 1)
  have hp := sliceInjective m PUnit.{1} (i + 1) hj
  exact ⟨fun a b => hs (hp (Subsingleton.elim _ _))⟩

theorem subsingleton_homology_of_homotopySphere {n j : ℕ} (M : OrientedHomotopySphere.{u} n)
    (h0 : 0 < j) (hj : j < n) : Subsingleton (Homology ℤ M.space j) := by
  have := subsingleton_homology_sphere h0 hj
  obtain ⟨e⟩ := M.homotopyEquivSphere
  have h := injective_of_retraction e.toFun e.invFun e.left_inv j
  exact ⟨fun a b => h (Subsingleton.elim
    (α := Homology ℤ (HandleSphere (n + 1)) j) _ _)⟩

theorem bijective_projection {X : Type u} [TopologicalSpace X] (A : Set X) (m : ℕ)
    (h1 : Subsingleton (Homology ℤ A (m + 1))) (h0 : Subsingleton (Homology ℤ A m)) :
    Bijective ((supportedComplex ℤ A).projection.homologyMap (m + 1)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := (exact_inclusion_projection A (m + 1) x).1 hx
    rw [Subsingleton.elim a 0, map_zero]
  · refine ((supportedComplex ℤ A).shortExact.exact_right m z).1 ?_
    obtain ⟨a, ha⟩ := subspace_surjective A m
      ((supportedComplex ℤ A).shortExact.connecting m z)
    rw [← ha, Subsingleton.elim a 0, map_zero]

end Novikov.HomotopySphere.EvenSurgery
