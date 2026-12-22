module

public import Novikov.WallSurgery.Tori.Normal.EdgeCollar
public import Novikov.WallSurgery.Tori.BoundaryPieces

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff unitInterval NNReal Topology.Homotopy

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n : ℕ}

theorem exists_homotopyInverse_rel_boundary (y : StructureRep k n) :
    ∃ g : C(Target k n, y.manifold),
      (∀ z : Target k n, ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ = 1 → radialNorm y (g z) = 1) ∧
      ∃ H : C(y.manifold × I, y.manifold),
        (∀ x, H (x, 0) = g (y.map x)) ∧ (∀ x, H (x, 1) = x) ∧
        ∀ x, radialNorm y x = 1 → ∀ t, H (x, t) = x := by
  obtain ⟨e, he⟩ := exists_outerHomeomorph y
  obtain ⟨h, hh⟩ := y.isHomotopyEquiv
  have hK : (h.invFun.comp y.map).Homotopic (ContinuousMap.id _) := hh ▸ h.left_inv
  have hmem : ∀ a : HandleSphere k × Torus n × ℝ≥0, edgePoint a ∈ outerTarget k n (1 / 2) := by
    intro a
    change 1 / 2 < ‖((edgePoint a).1 : EuclideanSpace ℝ (Fin k))‖
    rw [norm_edgePoint]
    exact lt_trans (by norm_num) (edgeRad_mem a.2.2.2).1
  set μ : (HandleSphere k × Torus n) × ℝ≥0 → Target k n :=
    fun a => edgePoint (a.1.1, a.1.2, a.2) with hμ
  set κ : (HandleSphere k × Torus n) × ℝ≥0 → y.manifold :=
    fun a => (e.symm ⟨μ a, hmem _⟩).1 with hκ
  have hμo : IsOpenEmbedding μ :=
    isOpenEmbedding_edgePoint.comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding
  have hyκ : ∀ a, y.map (κ a) = μ a := fun a =>
    (he (e.symm ⟨μ a, hmem _⟩)).symm.trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨μ a, hmem _⟩))
  have hκo : IsOpenEmbedding κ := by
    have h₁ : IsOpenEmbedding fun a : (HandleSphere k × Torus n) × ℝ≥0 =>
        (⟨μ a, hmem _⟩ : outerTarget k n (1 / 2)) := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (Continuous.subtype_mk hμo.continuous _)
        (fun a b h => hμo.injective (congrArg Subtype.val h)) fun U hU => ?_
      have e₁ : (fun a : (HandleSphere k × Torus n) × ℝ≥0 =>
          (⟨μ a, hmem _⟩ : outerTarget k n (1 / 2))) '' U = Subtype.val ⁻¹' (μ '' U) := by
        ext q
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨a, ha, rfl⟩
        · rintro ⟨a, ha, h⟩
          exact ⟨a, ha, Subtype.ext h⟩
      rw [e₁]
      exact (hμo.isOpenMap U hU).preimage continuous_subtype_val
    exact ((isOpen_outerTarget k n (1 / 2)).preimage
      y.map.continuous).isOpenEmbedding_subtypeVal.comp (e.symm.isOpenEmbedding.comp h₁)
  set i : C(HandleSphere k × Torus n, y.manifold) := ⟨fun a => κ (a, 0),
    hκo.continuous.comp (continuous_id.prodMk continuous_const)⟩ with hi
  set j : C(HandleSphere k × Torus n, Target k n) := ⟨fun a => μ (a, 0),
    hμo.continuous.comp (continuous_id.prodMk continuous_const)⟩ with hj
  obtain ⟨g, hg, -, H, h0, h1, hH⟩ := exists_homotopyInverse_under i j κ hκo (fun _ => rfl) μ hμo
    (fun _ => rfl) y.map (fun a => hyκ _) h.invFun hK
  have hjn : ∀ a, ‖((j a).1 : EuclideanSpace ℝ (Fin k))‖ = 1 := by
    intro a
    change ‖((edgePoint (a.1, a.2, 0)).1 : EuclideanSpace ℝ (Fin k))‖ = 1
    rw [norm_edgePoint]
    simp [edgeRad]
  have hin : ∀ a, radialNorm y (i a) = 1 := fun a => by
    change ‖((y.map (i a)).1 : EuclideanSpace ℝ (Fin k))‖ = 1
    have e₁ : y.map (i a) = j a := hyκ _
    rw [e₁]
    exact hjn a
  have hsurj : ∀ z : Target k n, ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ = 1 → ∃ a, j a = z := by
    intro z hz
    refine ⟨(⟨z.1, mem_sphere_zero_iff_norm.2 hz⟩, z.2), Prod.ext (Subtype.ext ?_) rfl⟩
    change ((edgePoint (⟨z.1.1, mem_sphere_zero_iff_norm.2 hz⟩, z.2, 0)).1 :
      EuclideanSpace ℝ (Fin k)) = z.1
    rw [coe_edgePoint]
    simp [edgeRad]
  refine ⟨g, fun z hz => ?_, H, h0, h1, fun x hx t => ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj z hz
    rw [hg]
    exact hin a
  · have hx' : ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖ = 1 := hx
    obtain ⟨a, ha⟩ := hsurj (y.map x) hx'
    have hxa : i a = x := by
      have h₁ : x ∈ y.map ⁻¹' outerTarget k n (1 / 2) := by
        change 1 / 2 < ‖((y.map x).1 : EuclideanSpace ℝ (Fin k))‖
        rw [hx']
        norm_num
      have h₂ : i a ∈ y.map ⁻¹' outerTarget k n (1 / 2) := by
        change 1 / 2 < radialNorm y (i a)
        rw [hin]
        norm_num
      have h₃ : e ⟨i a, h₂⟩ = e ⟨x, h₁⟩ := by
        refine Subtype.ext ?_
        rw [he, he]
        exact (hyκ _).trans ha
      exact congrArg Subtype.val (e.injective h₃)
    rw [← hxa]
    exact hH a t

end Novikov.WallSurgery.Tori
