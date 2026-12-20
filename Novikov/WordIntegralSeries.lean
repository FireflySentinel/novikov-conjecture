module

public import Novikov.WordMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open MeasureTheory IntegratedWords Filter Set

variable {G D : Type*} [Countable G] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  {l : RawSeries} {f : WordPoint G l → D}

omit [Countable G] [NormedSpace ℝ D] [CompleteSpace D] in
theorem integrable_wordMeasure_fiber (hf : Integrable f (wordMeasure G l)) (i : WordIndex G l) :
    Integrable (fun u => f ⟨i,u⟩) (volume.restrict (orthant i.1)) := by
  unfold wordMeasure at hf
  exact (sigma_mk_embedding i).integrable_map_iff.mp (hf.mono_measure
    (Measure.le_sum (fun j : WordIndex G l => (volume.restrict (orthant j.1)).map (Sigma.mk (β := fun k : WordIndex G l => Times k.1) j)) i))

omit [Countable G] [NormedSpace ℝ D] [CompleteSpace D] in
theorem summable_wordMeasure_integral_norm (hf : Integrable f (wordMeasure G l)) :
    Summable (fun i : WordIndex G l => ∫ u in orthant i.1, ‖f ⟨i,u⟩‖) := by
  unfold wordMeasure at hf
  convert hf.summable_integral using 1
  funext i
  rw [(sigma_mk_embedding i).integral_map]

theorem integral_wordMeasure_eq (hf : Integrable f (wordMeasure G l)) :
    ∫ x, f x ∂wordMeasure G l =
      ∑' m, ∑ j : Fin (l m).length, ∫ u in orthant m, ∑' g : Fin (m+1)→G, f ⟨⟨m,j,g⟩,u⟩ := by
  have hs := summable_wordMeasure_integral_norm hf
  have hI : Summable (fun i : WordIndex G l => ∫ u in orthant i.1, f ⟨i,u⟩) :=
    hs.of_norm_bounded fun i => norm_integral_le_integral_norm _
  rw [integral_wordMeasure hf,hI.tsum_sigma]
  apply tsum_congr
  intro m
  rw [(hI.sigma_factor m).tsum_prod,tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (orthant m)) (F := fun (g : Fin (m+1)→G) u => f ⟨⟨m,j,g⟩,u⟩)
    (fun g => integrable_wordMeasure_fiber hf ⟨m,j,g⟩) ((hs.sigma_factor m).prod_factor j)

end Novikov.PathCalculus
