module

public import Novikov.WallSurgery.Tori.Normal.Cells
public import Novikov.WallSurgery.Tori.Normal.TorusManifold
public import Novikov.HomotopySphere.EvenSurgery.Closing.CollapseInjective

@[expose] public section

noncomputable section

open Set Function Metric Topology unitInterval CategoryTheory CategoryTheory.Limits
open OAI.Topology.SingularHomology
open Novikov.HomotopySphere

namespace Novikov.WallSurgery.Tori

theorem isOpenEmbedding_sigmoidCircle :
    IsOpenEmbedding fun x : ℝ => ((unitInterval.sigmoid x : ℝ) : AddCircle (1 : ℝ)) := by
  have mem : ∀ x, (unitInterval.sigmoid x : ℝ) ∈ Ioo (0 : ℝ) 1 := fun x => by
    have h : unitInterval.sigmoid x ∈ range unitInterval.sigmoid := mem_range_self _
    rw [unitInterval.range_sigmoid] at h
    exact h
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((AddCircle.continuous_mk' 1).comp
      (continuous_subtype_val.comp Topology.isEmbedding_sigmoid.continuous)) ?_ ?_
  · intro x y h
    have hx : (unitInterval.sigmoid x : ℝ) ∈ Ico (0 : ℝ) (0 + 1) :=
      ⟨(mem x).1.le, by rw [zero_add]; exact (mem x).2⟩
    have hy : (unitInterval.sigmoid y : ℝ) ∈ Ico (0 : ℝ) (0 + 1) :=
      ⟨(mem y).1.le, by rw [zero_add]; exact (mem y).2⟩
    exact Topology.isEmbedding_sigmoid.injective
      (Subtype.ext ((AddCircle.coe_eq_coe_iff_of_mem_Ico hx hy).1 h))
  · intro U hU
    have o : IsOpen (unitInterval.sigmoid '' U) :=
      (IsOpenEmbedding.mk Topology.isEmbedding_sigmoid (by
        rw [unitInterval.range_sigmoid]
        exact isOpen_Ioo)).isOpenMap U hU
    obtain ⟨W, hW, e⟩ := isOpen_induced_iff.1 o
    have image : (fun x => (unitInterval.sigmoid x : ℝ)) '' U = Ioo (0 : ℝ) 1 ∩ W := by
      ext t
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h : unitInterval.sigmoid x ∈ Subtype.val ⁻¹' W := by
          rw [e]
          exact mem_image_of_mem _ hx
        exact ⟨mem x, h⟩
      · rintro ⟨ht, hw⟩
        have h : (⟨t, ht.1.le, ht.2.le⟩ : I) ∈ unitInterval.sigmoid '' U := by
          rw [← e]
          exact hw
        obtain ⟨x, hx, hxt⟩ := h
        exact ⟨x, hx, congrArg Subtype.val hxt⟩
    have split : (fun x : ℝ => ((unitInterval.sigmoid x : ℝ) : AddCircle (1 : ℝ))) '' U =
        ((↑) : ℝ → AddCircle (1 : ℝ)) '' (Ioo (0 : ℝ) 1 ∩ W) := by
      rw [← image, image_image]
    rw [split]
    exact QuotientAddGroup.isOpenMap_coe _ (isOpen_Ioo.inter hW)

theorem injective_cohomology_collapse {m : ℕ} (c : C(Torus (m + 2), OnePoint (Fin (m + 2) → ℝ)))
    (hc : ∀ t, c (cubeTorus (m + 2) t) = cubeCollapse (m + 2) t) :
    Injective (rationalCohomologyMap (TopCat.ofHom c) (m + 2)) := by
  let g : (Fin (m + 2) → ℝ) → Torus (m + 2) := fun v =>
    cubeTorus (m + 2) (cubeEmbedding (m + 2) v)
  have go : IsOpenEmbedding g := IsOpenEmbedding.piMap fun _ => isOpenEmbedding_sigmoidCircle
  have cg : ∀ v, c (g v) = (v : OnePoint (Fin (m + 2) → ℝ)) := fun v => by
    rw [hc]
    change extend (cubeEmbedding (m + 2)) (fun x => (x : OnePoint (Fin (m + 2) → ℝ)))
      (fun _ => OnePoint.infty) (cubeEmbedding (m + 2) v) = v
    exact (isOpenEmbedding_cubeEmbedding (m + 2)).injective.extend_apply _ _ v
  have only : ∀ (z) (v : Fin (m + 2) → ℝ), c z = (v : OnePoint (Fin (m + 2) → ℝ)) → z = g v := by
    intro z v h
    obtain ⟨t, rfl⟩ := cubeTorus_surjective (m + 2) z
    by_cases inner : ∀ i, (t i : ℝ) ∈ Ioo (0 : ℝ) 1
    · have : ∀ i, ∃ u, unitInterval.sigmoid u = t i := fun i => by
        have h : t i ∈ range unitInterval.sigmoid := by
          rw [unitInterval.range_sigmoid]
          exact inner i
        exact h
      choose u hu using this
      have e : cubeEmbedding (m + 2) u = t := funext hu
      rw [← e] at h ⊢
      change c (g u) = _ at h
      rw [cg] at h
      rw [OnePoint.coe_injective h]
    · obtain ⟨i, hi⟩ := not_forall.1 inner
      have b : t ∈ Cube.boundary (Fin (m + 2)) := by
        refine ⟨i, ?_⟩
        rcases (t i).2.1.eq_or_lt with h0 | h0
        · exact Or.inl (Subtype.ext h0.symm)
        rcases (t i).2.2.eq_or_lt with h1 | h1
        · exact Or.inr (Subtype.ext h1)
        exact (hi ⟨h0, h1⟩).elim
      rw [hc, cubeCollapse_boundary b] at h
      exact (OnePoint.infty_ne_coe v h).elim
  exact Novikov.HomotopySphere.EvenSurgery.Closing.injective_cohomology_of_collapse
    (torusManifold (m + 2)) c g go cg only

end Novikov.WallSurgery.Tori
