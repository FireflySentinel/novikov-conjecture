module

public import Novikov.WordIntegralSeries
public import Novikov.PathGeneralConvergence

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open IntegratedWords MeasureTheory Set Bost

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] {α : IsometricAction ℂ G A}
    {a : RawSeries} {T K L : ℝ} {d c : ℕ}

def fixedWordMass (p : CrossedProduct α) (K L : ℝ) (d c : ℕ) (i : WordIndex G a) : ℝ :=
  K^(i.1+1) * fixedCoefficientMajorant L d c i.1 * ∏ j, ‖p (i.2.2 j)‖

def fixedWordBound (p : CrossedProduct α) (T K L : ℝ) (d c : ℕ) (z : WordPoint G a) : ℝ :=
  (timeSimplex z.1.1 T).indicator (fun _ => fixedWordMass p K L d c z.1) z.2

theorem fixedWordMass_nonneg (p : CrossedProduct α) (hK : 0 ≤ K) (hL : 0 ≤ L) (i : WordIndex G a) :
    0 ≤ fixedWordMass p K L d c i := by
  have h := fixedCoefficientMajorant_nonneg L hL d c i.1
  exact mul_nonneg (mul_nonneg (pow_nonneg hK _) h) (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem fixedWordBound_nonneg (p : CrossedProduct α) (hK : 0 ≤ K) (hL : 0 ≤ L) (z : WordPoint G a) :
    0 ≤ fixedWordBound p T K L d c z :=
  indicator_nonneg (fun _ _ => fixedWordMass_nonneg p hK hL z.1) _

theorem fixedWordBound_fiber (p : CrossedProduct α) (T K L : ℝ) (d c : ℕ) (i : WordIndex G a) :
    Integrable (fun u => fixedWordBound p T K L d c ⟨i,u⟩) (volume.restrict (orthant i.1)) := by
  exact ((integrable_indicator_iff (measurableSet_timeSimplex i.1 T)).mpr
    (integrableOn_const (timeSimplex_measure_ne_top i.1 T) (C:=fixedWordMass p K L d c i))).mono_measure
    Measure.restrict_le_self

theorem fixedWordBound_fiber_integral (p : CrossedProduct α) (hT : 0 ≤ T) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (i : WordIndex G a) :
    (∫ u in orthant i.1, ‖fixedWordBound p T K L d c ⟨i,u⟩‖) =
      fixedWordMass p K L d c i * T^i.1 / i.1.factorial := by
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (fixedWordBound_nonneg p hK hL _)]
  change (∫ u in orthant i.1, (timeSimplex i.1 T).indicator (fun _ => fixedWordMass p K L d c i) u) = _
  rw [integral_indicator (measurableSet_timeSimplex _ _),Measure.restrict_restrict (measurableSet_timeSimplex _ _),
    inter_eq_left.mpr (show timeSimplex i.1 T ⊆ orthant i.1 from inter_subset_left),integral_const,
    Measure.real,Measure.restrict_apply_univ,timeSimplex_volume _ _ hT,smul_eq_mul]
  ring

theorem fixedWordMass_summable (p : CrossedProduct α) (hT : 0 ≤ T) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (d c : ℕ) (hc : ∀ m, ((a m).length:ℝ) ≤ K^(m+1)) :
    Summable (fun i : WordIndex G a => fixedWordMass p K L d c i * T^i.1 / i.1.factorial) := by
  let f (i : WordIndex G a) := fixedWordMass p K L d c i * T^i.1 / i.1.factorial
  have hf (i : WordIndex G a) : 0 ≤ f i := by
    have h := fixedWordMass_nonneg (d:=d) (c:=c) p hK hL i
    unfold f
    positivity
  have hm (m : ℕ) : Summable (fun q => f ⟨m,q⟩) := by
    apply (summable_prod_of_nonneg (fun q => hf ⟨m,q⟩)).mpr
    refine ⟨?_,Summable.of_finite⟩
    intro j
    have h := (summable_tuple_prod (fun g => ‖p g‖) p.summable_norm (fun _ => norm_nonneg _) (m+1)).1
    exact ((h.mul_left (K^(m+1)*fixedCoefficientMajorant L d c m)).mul_right (T^m)).div_const (m.factorial : ℝ)
  apply (summable_sigma_of_nonneg hf).mpr
  refine ⟨hm,?_⟩
  let B := max 1 L * max 1 K ^ 2 * max 1 ‖p‖
  have hB : 0 ≤ B := by unfold B; positivity
  refine Summable.of_nonneg_of_le (fun m => tsum_nonneg (fun q => hf ⟨m,q⟩)) ?_
    (summable_fixedn_majorant B T hB hT d c)
  intro m
  rw [(hm m).tsum_prod,tsum_fintype]
  have he (j : Fin (a m).length) :
      (∑' g : Fin (m+1)→G, f ⟨m,j,g⟩) =
        K^(m+1)*fixedCoefficientMajorant L d c m*‖p‖^(m+1)*T^m / m.factorial := by
    dsimp only [f,fixedWordMass]
    rw [tsum_div_const,tsum_mul_right,tsum_mul_left,
      (summable_tuple_prod (fun g => ‖p g‖) p.summable_norm (fun _ => norm_nonneg _) (m+1)).2,
      CrossedProduct.norm_eq_tsum]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hk := fixedCoefficientMajorant_nonneg L hL d c m
  refine (mul_le_mul_of_nonneg_right (hc m) (by positivity)).trans ?_
  have hh (b : ℝ) (hb : 0≤b) : b^(m+1) ≤ (max 1 b)^(d+m+1) :=
    (pow_le_pow_left₀ hb (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) (by omega))
  have hL' : L^(d+m+1) ≤ (max 1 L)^(d+m+1) := pow_le_pow_left₀ hL (le_max_right _ _) _
  have hK' := hh K hK
  have hp' := hh ‖p‖ (norm_nonneg p)
  unfold fixedCoefficientMajorant B
  rw [mul_pow,mul_pow,← pow_mul]
  calc
    _ ≤ (max 1 K)^(d+m+1) * ((max 1 K)^(d+m+1) *
        ((max 1 L)^(d+m+1)* (1+(d:ℝ)+m)^c * (1+(m:ℝ))^((3/4:ℝ)*m)) *
        (max 1 ‖p‖)^(d+m+1) * T^m / m.factorial) := by gcongr
    _ = _ := by rw [mul_comm 2 (d+m+1),pow_mul,pow_two]; ring

theorem fixedWordBound_integrable [Countable G] (p : CrossedProduct α) (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (d c : ℕ) (hc : ∀ m, ((a m).length:ℝ) ≤ K^(m+1)) :
    Integrable (fixedWordBound p T K L d c) (wordMeasure G a) := by
  unfold wordMeasure
  apply integrable_sum_measure
  · intro i
    exact (sigma_mk_embedding i).integrable_map_iff.mpr (fixedWordBound_fiber p T K L d c i)
  · refine (fixedWordMass_summable p hT hK hL d c hc).congr ?_
    intro i
    rw [(sigma_mk_embedding i).integral_map]
    exact (fixedWordBound_fiber_integral p hT hK hL i).symm

end Novikov.PathCalculus
