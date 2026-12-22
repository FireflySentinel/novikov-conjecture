module

public import Novikov.WallSurgery.Odd.LagrangianFormCollar

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff RealInnerProductSpace NNReal

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)
open Novikov.WallSurgery.Even (UniversalCover Cover sphereSign Orientation)

universe u v

section Collar

variable {k : ℕ} (a b : HandleSphere (k + 1))

theorem exists_exterior_collar {ι N : Type} [TopologicalSpace N]
    (g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), N))
    (hg : ∀ j, IsOpenEmbedding (g j)) (hdisj : Pairwise (Disjoint on fun j => range (g j)))
    (i : ι) :
    ∃ fc : C(ℝ≥0 × (Fin (2 * k) → ℝ), tubeExterior g), IsOpenEmbedding fc ∧
      ∀ q, (fc q).1 = g i (tubeCollarMap a b (q.1, q.2)) := by
  set V : ℝ≥0 × (Fin (2 * k) → ℝ) → ℝ × (Fin (2 * k) → ℝ) := Prod.map Subtype.val id with hV
  set F : ℝ≥0 × (Fin (2 * k) → ℝ) → N := g i ∘ tubeCollarMap a b ∘ V with hF
  have hmem : ∀ q, F q ∈ tubeExterior g := fun q h => by
    have h' := (mem_tubeRegion_apply g (fun j => (hg j).injective) hdisj i (tubeCollarMap a b (V q))).1 h
    rw [mem_ball_zero_iff, norm_snd_tubeCollarMap] at h'
    exact (Real.one_le_exp q.1.2).not_gt h'
  have hVe : IsEmbedding V := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  have h1 : IsEmbedding F :=
    (hg i).isEmbedding.comp ((isOpenEmbedding_tubeCollarMap a b).isEmbedding.comp hVe)
  have hopen : IsOpen (range (codRestrict F (tubeExterior g) hmem)) := by
    have e : range (codRestrict F (tubeExterior g) hmem) =
        Subtype.val ⁻¹' range (g i ∘ tubeCollarMap a b) := by
      ext x
      constructor
      · rintro ⟨q, rfl⟩
        exact ⟨V q, rfl⟩
      · rintro ⟨⟨s, u⟩, h⟩
        have hs : 0 ≤ s := by
          by_contra hs
          refine x.2 ?_
          rw [← h]
          refine (mem_tubeRegion_apply g (fun j => (hg j).injective) hdisj i
            (tubeCollarMap a b (s, u))).2 ?_
          rw [mem_ball_zero_iff, norm_snd_tubeCollarMap]
          exact Real.exp_lt_one_iff.2 (not_le.1 hs)
        exact ⟨(⟨s, hs⟩, u), Subtype.ext h⟩
    rw [e]
    exact ((hg i).comp (isOpenEmbedding_tubeCollarMap a b)).isOpen_range.preimage
      continuous_subtype_val
  exact ⟨⟨codRestrict F (tubeExterior g) hmem, h1.continuous.codRestrict hmem⟩,
    ⟨h1.codRestrict (tubeExterior g) hmem, hopen⟩, fun _ => rfl⟩

end Collar

end Novikov.WallSurgery.Odd
