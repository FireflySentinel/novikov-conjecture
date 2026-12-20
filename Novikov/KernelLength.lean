module

public import NovikovDefinitions.KernelControl
public import NovikovDefinitions.KernelEstimates

public import Novikov.Curvature
public import Novikov.PathSimplex
public import Novikov.KernelIntegral

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Set Filter
open scoped Matrix.Norms.Operator ENNReal Classical

variable {G : Type*} [SeminormedGroup G] {m : ℕ}



theorem totalLength_nonneg (g : Fin (m+1) → G) : 0 ≤ totalLength g :=
  Finset.sum_nonneg fun _ _ => norm_nonneg' _

theorem lengthFactor_nonneg {ζ n : ℝ} (hζ : 0 ≤ ζ) (hn : 0 ≤ n) (m : ℕ) :
    0 ≤ lengthFactor ζ n m := by
  unfold lengthFactor
  positivity

omit [SeminormedGroup G] in
theorem lintegral_massAtLength (l : RawSeries) (f : WordPoint G l → ℝ≥0∞) :
    ∫⁻ x, f x ∂wordMeasure G l = ∑' m, massAtLength l f m :=
  lintegral_wordMeasure_eq f

theorem time_lintegral_le (f : Times m → ℝ≥0∞) {T C : ℝ} (hT : 0 ≤ T)
    (h : ∀ u ∈ orthant m, f u ≠ 0 → totalTime u ≤ T ∧ f u ≤ ENNReal.ofReal C) :
    ∫⁻ u in orthant m, f u ≤ ENNReal.ofReal C * ENNReal.ofReal (T^m / m.factorial) := by
  calc
    _ ≤ ∫⁻ u in orthant m, (timeSimplex m T).indicator (fun _ => ENNReal.ofReal C) u := by
      refine lintegral_mono_ae ((ae_restrict_mem (orthant_measurable m)).mono fun u hu => ?_)
      by_cases he : f u = 0
      · simp [he]
      have H := h u hu he
      rw [indicator_of_mem (show u ∈ timeSimplex m T from ⟨hu,H.1⟩)]
      exact H.2
    _ = _ := by
      rw [lintegral_indicator (measurableSet_timeSimplex _ _),
        Measure.restrict_restrict (measurableSet_timeSimplex _ _),
        inter_eq_left.mpr (show timeSimplex m T ⊆ orthant m from inter_subset_left),
        setLIntegral_const,← timeSimplex_volume m T hT,
        ENNReal.ofReal_toReal (timeSimplex_measure_ne_top _ _)]

variable {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] (p : Matrix d d (CutAlgebra α))

theorem weightedBlock_nonneg (κ : ℝ) (g : Fin (m+1) → G) :
    0 ≤ weightedBlock p κ g :=
  mul_nonneg (Real.exp_pos _).le (blockNorm_nonneg _)


theorem weightedBlock_sum {κ : ℝ} (hp : Summable fun g => Real.exp (κ * ‖g‖) * pointWeight p g) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ m : ℕ,
      (∑' g : Fin (m+1) → G, ENNReal.ofReal (weightedBlock p κ g)) ≤ ENNReal.ofReal (M^(m+1)) := by
  obtain ⟨M,hM,hs⟩ := wordBlock_moment_uniform p norm κ hp
  refine ⟨M,hM,fun m => ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (weightedBlock_nonneg p κ) (hs m).1]
  exact ENNReal.ofReal_le_ofReal (hs m).2

variable {κ M T K ζ n b : ℝ} {l : RawSeries} {f : WordPoint G l → ℝ≥0∞}

theorem integrated_majorant (hT : 0 ≤ T) (hb : 0 ≤ b)
    (hM : (∑' g : Fin (m+1) → G, ENNReal.ofReal (weightedBlock p κ g)) ≤
        ENNReal.ofReal (M^(m+1))) (hM₀ : 0 ≤ M) (j : Fin (l m).length)
    (hf : ∀ (g : Fin (m+1) → G) u, u ∈ orthant m → f ⟨⟨m,j,g⟩,u⟩ ≠ 0 →
        totalTime u ≤ T ∧ f ⟨⟨m,j,g⟩,u⟩ ≤ ENNReal.ofReal (b * weightedBlock p κ g)) :
    (∑' g : Fin (m+1) → G, ∫⁻ u in orthant m, f ⟨⟨m,j,g⟩,u⟩) ≤
      ENNReal.ofReal (b * M^(m+1) * (T^m / m.factorial)) := by
  calc
    _ ≤ ∑' g : Fin (m+1) → G, (ENNReal.ofReal b * ENNReal.ofReal (weightedBlock p κ g)) *
        ENNReal.ofReal (T^m / m.factorial) := by
      apply ENNReal.tsum_le_tsum
      intro g
      rw [← ENNReal.ofReal_mul hb]
      exact time_lintegral_le _ hT (hf g)
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul hb]
      gcongr


theorem massAtLength_le (hT : 0 ≤ T) (hb : 0 ≤ b)
    (hM : (∑' g : Fin (m+1) → G, ENNReal.ofReal (weightedBlock p κ g)) ≤
        ENNReal.ofReal (M^(m+1))) (hM₀ : 0 ≤ M)
    (hf : ∀ (j : Fin (l m).length) (g : Fin (m+1) → G) u, u ∈ orthant m →
        f ⟨⟨m,j,g⟩,u⟩ ≠ 0 → totalTime u ≤ T ∧
          f ⟨⟨m,j,g⟩,u⟩ ≤ ENNReal.ofReal (b * weightedBlock p κ g)) :
    massAtLength l f m ≤
      ENNReal.ofReal ((l m).length * (b * M^(m+1) * (T^m / m.factorial))) := by
  unfold massAtLength
  apply (Finset.sum_le_sum (fun j _ => integrated_majorant p hT hb hM hM₀ j (hf j))).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,ENNReal.ofReal_mul
    (Nat.cast_nonneg _)]
  simp

theorem massAtLength_exponential {D : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b)
    (hn : 0 ≤ n) (hζ : 0 ≤ ζ) (hK : 0 ≤ K)
    (hM : (∑' g : Fin (m+1) → G, ENNReal.ofReal (weightedBlock p κ g)) ≤
        ENNReal.ofReal (M^(m+1))) (hM₀ : 0 ≤ M)
    (hl : ((l m).length : ℝ) ≤ D^(m+1))
    (hf : ∀ (j : Fin (l m).length) (g : Fin (m+1) → G) u, u ∈ orthant m →
        f ⟨⟨m,j,g⟩,u⟩ ≠ 0 → totalTime u ≤ T ∧
          f ⟨⟨m,j,g⟩,u⟩ ≤ ENNReal.ofReal
            (K^(m+1) * b * lengthFactor ζ n m * weightedBlock p κ g)) :
    massAtLength l f m ≤ ENNReal.ofReal (D*K*M*b * kernelLengthTerm (D*K*M*T) ζ n m) := by
  have hx := lengthFactor_nonneg hζ hn m
  refine (massAtLength_le p hT (by positivity) hM hM₀ hf).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans_eq ?_
  unfold lengthFactor kernelLengthTerm
  simp only [pow_succ,mul_pow]
  ring

end Novikov.PathCalculus
