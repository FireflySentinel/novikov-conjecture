module

public import Novikov.SmoothStructure.Handle.Squeeze

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric

namespace Novikov

theorem exists_squeeze_interval (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (R δ' : ℝ), 0 < δ' ∧
      ∃ ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin m) × unitInterval)
        (EuclideanSpace ℝ (Fin m) × unitInterval),
      (∀ z : EuclideanSpace ℝ (Fin m) × unitInterval, z.1 ≠ 0 → z ∈ ψ.source) ∧
      (∀ z, R ≤ ‖z.1‖ ∨ (z.2 : ℝ) ≤ δ' → ψ z = z) ∧
      (∀ z ∈ ψ.source, ((ψ z).2 = 1 ↔ z.2 = 1)) ∧
      ∀ z ∈ ψ.source, ¬(‖(ψ z).1‖ ≤ 1 ∧ δ ≤ ((ψ z).2 : ℝ)) := by
  obtain ⟨R, δ', δ'0, ψ, ψsrc, -, -, ψI, ψsI, ψtop, ψid, ψK⟩ := exists_squeeze m hδ hδ1
  let toR : EuclideanSpace ℝ (Fin m) × unitInterval → EuclideanSpace ℝ (Fin m) × ℝ :=
    fun z => (z.1, (z.2 : ℝ))
  have toRc : Continuous toR := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let back : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) × unitInterval :=
    fun w => (w.1, projIcc 0 1 zero_le_one w.2)
  have backc : Continuous back := continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
  have rt : ∀ w : EuclideanSpace ℝ (Fin m) × ℝ, w.2 ∈ Icc (0 : ℝ) 1 → toR (back w) = w := by
    intro w hw
    refine Prod.ext rfl ?_
    change ((projIcc (0 : ℝ) 1 zero_le_one w.2 : unitInterval) : ℝ) = w.2
    rw [projIcc_of_mem zero_le_one hw]
  have tr : ∀ z, back (toR z) = z := fun z => Prod.ext rfl (projIcc_val zero_le_one z.2)
  have v1 : ∀ z : EuclideanSpace ℝ (Fin m) × unitInterval, toR z ∈ ψ.source →
      toR (back (ψ (toR z))) = ψ (toR z) := fun z hz => rt _ (ψI _ hz z.2.2)
  have v2 : ∀ w : EuclideanSpace ℝ (Fin m) × unitInterval, toR w ∈ ψ.target →
      toR (back (ψ.symm (toR w))) = ψ.symm (toR w) := fun w hw => rt _ (ψsI _ hw w.2.2)
  refine ⟨R, δ', δ'0,
    { toFun := fun z => back (ψ (toR z))
      invFun := fun w => back (ψ.symm (toR w))
      source := toR ⁻¹' ψ.source
      target := toR ⁻¹' ψ.target
      map_source' := fun z hz => by
        change toR (back (ψ (toR z))) ∈ ψ.target
        rw [v1 z hz]
        exact ψ.map_source hz
      map_target' := fun w hw => by
        change toR (back (ψ.symm (toR w))) ∈ ψ.source
        rw [v2 w hw]
        exact ψ.map_target hw
      left_inv' := fun z hz => by
        rw [v1 z hz, ψ.left_inv hz, tr]
      right_inv' := fun w hw => by
        rw [v2 w hw, ψ.right_inv hw, tr]
      open_source := ψ.open_source.preimage toRc
      open_target := ψ.open_target.preimage toRc
      continuousOn_toFun := backc.comp_continuousOn
        (ψ.continuousOn.comp toRc.continuousOn fun _ hz => hz)
      continuousOn_invFun := backc.comp_continuousOn
        (ψ.continuousOn_symm.comp toRc.continuousOn fun _ hw => hw) },
    fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz hc => ?_⟩
  · change toR z ∈ ψ.source
    rw [ψsrc]
    exact fun c => hz (Prod.ext_iff.1 c).1
  · change back (ψ (toR z)) = z
    rw [ψid (toR z) hz, tr]
  · change (back (ψ (toR z))).2 = 1 ↔ z.2 = 1
    have a : ((back (ψ (toR z))).2 : ℝ) = (ψ (toR z)).2 := (Prod.ext_iff.1 (v1 z hz)).2
    rw [Subtype.ext_iff, Subtype.ext_iff, a]
    exact ψtop (toR z) hz
  · have a : toR (back (ψ (toR z))) = ψ (toR z) := v1 z hz
    refine ψK (toR z) hz z.2.2 ?_
    rw [← a]
    exact hc

theorem exists_squeezed_embedding {V : Type*} [TopologicalSpace V] (Y : Opens V) {m : ℕ}
    (e : Y ≃ₜ EuclideanSpace ℝ (Fin m)) (Z : Opens Y) (hZ : ∀ y, y ∈ Z ↔ e y ≠ 0) (bad : Set V)
    (hbad : ∀ p ∈ bad, ∃ hp : p ∈ Y, ‖e ⟨p, hp⟩‖ ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (R δ' : ℝ), 0 < δ' ∧ ∃ F : Z × unitInterval → V × unitInterval, IsOpenEmbedding F ∧
      (∀ w, R ≤ ‖e w.1.1‖ ∨ (w.2 : ℝ) ≤ δ' → F w = ((w.1.1 : V), w.2)) ∧
      (∀ w, (F w).2 = 1 ↔ w.2 = 1) ∧
      (∀ w, ¬((F w).1 ∈ bad ∧ δ ≤ ((F w).2 : ℝ))) ∧
      (∀ w, (F w).1 ∈ Y) ∧
      ∀ z : Z, (F (z, 1)).1 ∉ (fun v => (e.symm v : V)) '' closedBall 0 1 := by
  obtain ⟨R, δ', δ'0, ψ, src, ψid, ψtop, ψK⟩ := exists_squeeze_interval m hδ hδ1
  let j0 : Z × unitInterval → EuclideanSpace ℝ (Fin m) × unitInterval := fun w => (e w.1.1, w.2)
  have j0o : IsOpenEmbedding j0 :=
    (e.isOpenEmbedding.comp Z.isOpen.isOpenEmbedding_subtypeVal).prodMap IsOpenEmbedding.id
  have j0s : ∀ w, j0 w ∈ ψ.source := fun w => src _ ((hZ _).1 w.1.2)
  let F : Z × unitInterval → V × unitInterval :=
    fun w => ((e.symm (ψ (j0 w)).1 : V), (ψ (j0 w)).2)
  have Fo : IsOpenEmbedding F := by
    have a : IsOpenEmbedding (ψ.source.domRestrict ψ) := ψ.isOpenEmbedding_restrict
    have b : IsOpenEmbedding fun w => (⟨j0 w, j0s w⟩ : ψ.source) :=
      IsOpenEmbedding.of_comp _ ψ.open_source.isOpenEmbedding_subtypeVal j0o
    have c : IsOpenEmbedding (Prod.map (fun v => (e.symm v : V)) (id : unitInterval → _)) :=
      (Y.isOpen.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding).prodMap IsOpenEmbedding.id
    exact c.comp (a.comp b)
  refine ⟨R, δ', δ'0, F, Fo, fun w hw => ?_, fun w => ψtop _ (j0s w), fun w c => ?_,
    fun w => (e.symm _).2, fun z hc => ?_⟩
  · have a : ψ (j0 w) = j0 w := ψid _ hw
    change ((e.symm (ψ (j0 w)).1 : V), (ψ (j0 w)).2) = _
    rw [a]
    change ((e.symm (e w.1.1) : V), w.2) = _
    rw [e.symm_apply_apply]
  · obtain ⟨hp, hn⟩ := hbad _ c.1
    have a : e ⟨(F w).1, hp⟩ = (ψ (j0 w)).1 := e.apply_symm_apply _
    rw [a] at hn
    exact ψK _ (j0s w) ⟨hn, c.2⟩
  · obtain ⟨v, hv, ev⟩ := hc
    have a : (ψ (j0 (z, 1))).1 = v := (e.symm.injective (Subtype.ext ev)).symm
    have t : (ψ (j0 (z, 1))).2 = 1 := (ψtop _ (j0s (z, 1))).2 rfl
    refine ψK _ (j0s (z, 1)) ⟨a ▸ mem_closedBall_zero_iff.1 hv, ?_⟩
    rw [t]
    exact hδ1.le

end Novikov
