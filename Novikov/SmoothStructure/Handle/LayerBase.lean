module

public import Novikov.SmoothStructure.Handle.Gluing
public import Novikov.SmoothStructure.Handle.TorusMap

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing HandleDomain

open scoped Classical

theorem comapLocal_restrict_eq {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [TopologicalSpace N]
    {α β : DiffStructure I N} {U : Opens N} (h : α.restrict U = β.restrict U) {f : M → N}
    (hf : IsLocalHomeomorph f) (O : Opens M) (hO : ∀ x ∈ O, f x ∈ U) :
    (α.comapLocal f hf).restrict O = (β.comapLocal f hf).restrict O := by
  have key : ∀ α β : DiffStructure I N, α.SmoothOn β id U →
      (α.comapLocal f hf).SmoothOn (β.comapLocal f hf) id O := by
    intro α β h
    refine smoothOn_into_comapLocal β hf O.isOpen continuousOn_id ?_
    have c := smoothOn_comp_general h ((smooth_comapLocal α hf).smoothOn (O : Set M))
      (show MapsTo f O U from hO)
    exact c
  exact restrict_eq_of_smoothOn_id (key α β (smoothOn_id_of_restrict_eq h))
    (key β α (smoothOn_id_of_restrict_eq h.symm))

theorem exists_concordance_comap {k : ℕ} {V V' : Type*} [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace (k + 1)) V] [IsManifold (manifoldModel (k + 1)) ∞ V]
    [TopologicalSpace V'] [ChartedSpace (ManifoldHalfSpace (k + 1)) V']
    [IsManifold (manifoldModel (k + 1)) ∞ V']
    {σ : DiffStructure (manifoldModel (k + 1)) V}
    (Γ : (ofChartedSpace (manifoldModel (k + 1)) V).Concordance σ) {f : V' → V}
    (fe : IsOpenEmbedding f)
    (std : (ofChartedSpace (manifoldModel (k + 1)) V).comap f fe
      = ofChartedSpace (manifoldModel (k + 1)) V') :
    ∃ A : (ofChartedSpace (manifoldModel (k + 1)) V').Concordance (σ.comap f fe),
      ∀ hF : IsOpenEmbedding (Prod.map f (id : unitInterval → _)),
        A.total = Γ.total.comap _ hF := by
  have Fe : IsOpenEmbedding (Prod.map f (id : unitInterval → _)) := fe.prodMap IsOpenEmbedding.id
  have bd : (ofChartedSpace (manifoldModel (k + 1)) V').boundary
      = f ⁻¹' (ofChartedSpace (manifoldModel (k + 1)) V).boundary := by
    have a := boundary_comapLocal (ofChartedSpace (manifoldModel (k + 1)) V) fe.isLocalHomeomorph
    rwa [← comap_eq_comapLocal _ fe, std] at a
  have corners : (Γ.total.comap _ Fe).HasProductCorners
      (ofChartedSpace (manifoldModel (k + 1)) V').boundary interval.boundary := by
    rw [bd]
    exact HasProductCorners.comap (k := k) Γ.corners Fe fun _ => rfl
  have z0 : (ofChartedSpace (manifoldModel (k + 1)) V').IsSliceOf (Γ.total.comap _ Fe) 0 := by
    rw [← std]
    exact Γ.slice_zero.comap fe Fe fun _ => rfl
  exact ⟨{ total := Γ.total.comap _ Fe, corners := corners, slice_zero := z0,
           slice_one := Γ.slice_one.comap fe Fe fun _ => rfl }, fun _ => rfl⟩

def layerBad {k n q : ℕ} (h : k + n = q + 1 + 1) (c : ℝ) : Set (TorusDomain h) :=
  {p | n ≠ 0 ∧ ‖first (torusConstraint h) p‖ ≤ c ∧
    ∀ i, (second (torusConstraint h) p i).re ≤ -(Real.sqrt 2 / 2)}

theorem isClosed_layerBad {k n q : ℕ} (h : k + n = q + 1 + 1) (c : ℝ) : IsClosed (layerBad h c) := by
  by_cases hn : n = 0
  · have e : layerBad h c = ∅ := eq_empty_of_forall_notMem fun p hp => hp.1 hn
    rw [e]
    exact isClosed_empty
  have e : layerBad h c = {p | ‖first (torusConstraint h) p‖ ≤ c} ∩
      ⋂ i, {p | (second (torusConstraint h) p i).re ≤ -(Real.sqrt 2 / 2)} := by
    ext p
    simp [layerBad, hn]
  rw [e]
  exact (isClosed_le (continuous_first (torusConstraint h)).norm continuous_const).inter
    (isClosed_iInter fun i => isClosed_le (Complex.continuous_re.comp
      ((continuous_apply i).comp (continuous_second (torusConstraint h)))) continuous_const)

def layerDomain {k n q : ℕ} (h : k + n = q + 1 + 1) (c : ℝ) (δ : ℝ) :
    Opens (TorusDomain h × unitInterval) :=
  ⟨(layerBad h c ×ˢ {t : unitInterval | δ ≤ (t : ℝ)})ᶜ,
    ((isClosed_layerBad h c).prod
      (isClosed_le continuous_const continuous_subtype_val)).isOpen_compl⟩

end Novikov
