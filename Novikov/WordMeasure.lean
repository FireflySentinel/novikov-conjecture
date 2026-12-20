module

public import NovikovDefinitions.KernelEstimates

public import Novikov.WordKernel
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords MeasureTheory Set Function Filter
open scoped ENNReal

theorem sigma_mk_embedding {ι : Type*} {U : ι → Type*}
    [∀ i, MeasurableSpace (U i)] (i : ι) : MeasurableEmbedding (Sigma.mk (β := U) i) := by
  refine ⟨sigma_mk_injective,measurable_sigma_mk i,?_⟩
  intro s hs
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro j
  change MeasurableSet ((Sigma.mk (β := U) j) ⁻¹' (Sigma.mk i '' s))
  by_cases h : i = j
  · subst j
    rwa [preimage_image_eq _ sigma_mk_injective]
  · have e : (Sigma.mk (β := U) j) ⁻¹' (Sigma.mk i '' s) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro x ⟨y,_,he⟩
      exact h (congrArg Sigma.fst he)
    rw [e]
    exact MeasurableSet.empty

variable (G : Type*) (l : RawSeries)







variable {G l}



theorem WordIndex.term_mem (i : WordIndex G l) : i.term ∈ l i.1 :=
  List.get_mem _ _

theorem lintegral_wordMeasure (f : WordPoint G l → ℝ≥0∞) :
    ∫⁻ x, f x ∂wordMeasure G l =
      ∑' i : WordIndex G l, ∫⁻ u in orthant i.1, f ⟨i,u⟩ := by
  unfold wordMeasure
  rw [lintegral_sum_measure]
  exact tsum_congr fun i => (sigma_mk_embedding i).lintegral_map f

theorem lintegral_wordMeasure_eq (f : WordPoint G l → ℝ≥0∞) :
    ∫⁻ x, f x ∂wordMeasure G l =
      ∑' m, ∑ j : Fin (l m).length, ∑' g : Fin (m+1) → G,
        ∫⁻ u in orthant m, f ⟨⟨m,j,g⟩,u⟩ := by
  rw [lintegral_wordMeasure,ENNReal.tsum_sigma']
  refine tsum_congr fun m => ?_
  rw [ENNReal.tsum_prod',tsum_fintype]

theorem ae_wordMeasure_iff [Countable G] {P : WordPoint G l → Prop} :
    (∀ᵐ x ∂wordMeasure G l, P x) ↔
      ∀ i : WordIndex G l, ∀ᵐ u ∂volume.restrict (orthant i.1), P ⟨i,u⟩ := by
  unfold wordMeasure
  rw [Measure.ae_sum_iff]
  exact forall_congr' fun i => (sigma_mk_embedding i).ae_map_iff

theorem aestronglyMeasurable_wordMeasure_iff [Countable G]
    {D : Type*} [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D] {f : WordPoint G l → D} :
    AEStronglyMeasurable f (wordMeasure G l) ↔
      ∀ i : WordIndex G l, AEStronglyMeasurable (fun u => f ⟨i,u⟩)
        (volume.restrict (orthant i.1)) := by
  unfold wordMeasure
  rw [aestronglyMeasurable_sum_measure_iff]
  exact forall_congr' fun i => (sigma_mk_embedding i).aestronglyMeasurable_map_iff

theorem integral_wordMeasure [Countable G]
    {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {f : WordPoint G l → D}
    (hf : Integrable f (wordMeasure G l)) :
    ∫ x, f x ∂wordMeasure G l =
      ∑' i : WordIndex G l, ∫ u in orthant i.1, f ⟨i,u⟩ := by
  unfold wordMeasure at hf ⊢
  rw [integral_sum_measure hf]
  exact tsum_congr fun i => (sigma_mk_embedding i).integral_map f

end Novikov.PathCalculus
