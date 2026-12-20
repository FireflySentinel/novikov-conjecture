module

public import NovikovDefinitions.KernelControl
public import NovikovDefinitions.Curvature

public import Novikov.Curvature.ExteriorBound
public import Novikov.Curvature.TimeKernel
public import Novikov.Curvature.BetaBound
public import Novikov.Curvature.LayerRepresentation
public import Novikov.Curvature.Density
public import Novikov.Curvature.ScoreColumns
public import Novikov.Curvature.SmoothedVelocity
public import Novikov.Curvature.ExteriorDerivative
public import Novikov.Curvature.CoefficientBound
public import Novikov.Curvature.WeightedKernelMeasure
public import Novikov.Curvature.Terminal
public import Novikov.Curvature.ColumnMass
public import Novikov.Curvature.ScaledKernels

@[expose] public section

open scoped BigOperators RealInnerProductSpace
open Filter MeasureTheory
open scoped ContDiff Matrix

namespace Novikov

noncomputable section


theorem dyadicRadius_succ (L n : ℝ) (j : ℕ) : dyadicRadius L n (j+1) = 2*dyadicRadius L n j := by
  unfold dyadicRadius
  rw [pow_succ]
  ring

theorem chartWindowRadius_pos {L n ρ : ℝ} (hL : 0 < L) (hn : 0 < n) (hρ : 0 < ρ) (J j : ℕ) :
    0 < chartWindowRadius L n ρ J j := by
  unfold chartWindowRadius
  split_ifs
  · unfold dyadicRadius; positivity
  · exact hρ

theorem dyadicRadius_reverse_sum (L n : ℝ) (J k : ℕ) (hk : k ≤ J+1) :
    ∑ i ∈ Finset.range k, dyadicRadius L n (J-i) = 2*dyadicRadius L n J - dyadicRadius L n (J+1-k) := by
  induction k with
  | zero => simp [dyadicRadius_succ]
  | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega)]
      rw [show J+1-k=J-k+1 by omega, dyadicRadius_succ, show J+1-(k+1)=J-k by omega]
      ring

theorem chartWindowRadius_window_small {L n ρ : ℝ} (hL : 0 < L) (hn : 0 < n) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1/32) (J : ℕ) (hJ : dyadicRadius L n J ≤ 1/32) (j : ℕ) (hj : j ≤ J) :
    (∑ i ∈ Finset.range (J+1-(j+1)), chartWindowRadius L n ρ J (J+1-i)) + chartWindowRadius L n ρ J (j+1) ≤ 1/8 := by
  by_cases h : j=J
  · subst j
    simp [chartWindowRadius]
    linarith
  · have hj' : j<J := by omega
    have hsum : ∑ i ∈ Finset.range (J+1-(j+1)), chartWindowRadius L n ρ J (J+1-i) =
        ρ + ∑ i ∈ Finset.range (J-(j+1)), dyadicRadius L n (J-i) := by
      rw [show J+1-(j+1) = (J-(j+1))+1 by omega, Finset.sum_range_succ']
      simp only [Nat.sub_zero]
      rw [show chartWindowRadius L n ρ J (J+1)=ρ by simp [chartWindowRadius]]
      rw [add_comm]
      refine congrArg (fun x : ℝ => ρ+x) (Finset.sum_congr rfl fun i hi => ?_)
      have hi' : i < J-(j+1) := Finset.mem_range.1 hi
      simp [chartWindowRadius,show J+1-(i+1)=J-i by omega]
    rw [hsum,dyadicRadius_reverse_sum L n J (J-(j+1)) (by omega)]
    have hp (k : ℕ) : 0 ≤ dyadicRadius L n k := by unfold dyadicRadius; positivity
    rw [chartWindowRadius,ite_eq_left (by omega),show J+1-(J-(j+1))=j+2 by omega,dyadicRadius_succ]
    linarith [hp (j+1)]

theorem chartWindowRadius_window {L n ρ : ℝ} (hL : 0 < L) (hn : 0 < n) (hρ : 0 < ρ)
    (hρ' : ρ ≤ 1/32) (J : ℕ) (hJ : dyadicRadius L n J ≤ 1/32) (j : ℕ) (hj : j ≤ J) :
    (∑ i ∈ Finset.range (J+1-(j+1)), chartWindowRadius L n ρ J (J+1-i)) + chartWindowRadius L n ρ J (j+1) ≤ 1/2 :=
  (chartWindowRadius_window_small hL hn hρ hρ' J hJ j hj).trans (by norm_num)

theorem dyadicCurvatureEnergy (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L n : ℝ), 0 < L → 0 < n → ∀ J : ℕ,
    ∑ j ∈ Finset.range J, n * (1+(j:ℝ)) * √(dyadicRadius L n (j+1)) *
      ((1+(j:ℝ))^p / dyadicRadius L n j) ≤ C * n ^ (3/2:ℝ) / √L := by
  let a : ℝ := (√(2:ℝ))⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : ‖a‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos ha]
    have hs : 1 < √(2:ℝ) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    simpa [a] using (inv_lt_one_of_one_lt₀ hs)
  have hs0 : Summable (fun j : ℕ => (j:ℝ)^(p+1) * a^j) :=
    summable_pow_mul_geometric_of_norm_lt_one (p+1) ha1
  have hs1 : Summable (fun j : ℕ => ((j+1:ℕ):ℝ)^(p+1) * a^(j+1)) :=
    (summable_nat_add_iff 1).2 hs0
  have hs : Summable (fun j : ℕ => (1+(j:ℝ))^(p+1) * a^j) := by
    have h := hs1.mul_right a⁻¹
    convert h using 1
    ext j
    rw [Nat.cast_add, Nat.cast_one, add_comm 1, pow_succ]
    field_simp
    rw [pow_succ]
  let S := ∑' j : ℕ, (1+(j:ℝ))^(p+1) * a^j
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨√2*S, by positivity, fun L n hL hn J => ?_⟩
  have ht (j : ℕ) : n * (1+(j:ℝ)) * √(dyadicRadius L n (j+1)) *
      ((1+(j:ℝ))^p / dyadicRadius L n j) =
        √2 * n ^ (3/2:ℝ) / √L * ((1+(j:ℝ))^(p+1) * a^j) := by
    let ρ := dyadicRadius L n j
    have hρ : 0 < ρ := by dsimp [ρ, dyadicRadius]; positivity
    have he : dyadicRadius L n (j+1) = 2 * ρ := by dsimp [ρ,dyadicRadius]; rw [pow_succ]; ring
    have hsρ : √ρ = (√(2:ℝ))^j * √L / √n := by
      dsimp [ρ, dyadicRadius]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
      congr 2
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ)),
        ← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ))]
      congr 1
      ring
    rw [he, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    change n * (1+(j:ℝ)) * (√2 * √ρ) * ((1+(j:ℝ))^p / ρ) = _
    have he' : n ^ (3/2:ℝ) = n * √n := by
      rw [Real.sqrt_eq_rpow]
      calc n ^ (3/2:ℝ) = n^(1+1/2:ℝ) := by norm_num
        _ = _ := by rw [Real.rpow_add hn, Real.rpow_one]
    have hρval : ρ = ((√(2:ℝ))^j * √L / √n)^2 := by
      rw [← hsρ, Real.sq_sqrt hρ.le]
    rw [hsρ, hρval, he', pow_succ, show a^j = ((√(2:ℝ))^j)⁻¹ from inv_pow _ _]
    field_simp
    ring
  rw [Finset.sum_congr rfl (fun j _ => ht j), ← Finset.mul_sum]
  calc √2 * n^(3/2:ℝ) / √L * (∑ j ∈ Finset.range J, (1+(j:ℝ))^(p+1) * a^j)
      ≤ √2 * n^(3/2:ℝ) / √L * S :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)
    _ = _ := by ring


theorem chartScoreDyadicEnergy_fixed (c : ℝ) : let CG := scoreCG c; 0 < CG ∧ ∀ ηstar : ℝ,
    0 < ηstar → ηstar ≤ 1/1000 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G],
    ∀ {r : ℝ}, 1 ≤ r → (∀ j : G, ∑ i, scoreMatrix r i j ≤ Real.exp (c*r)) →
    ∀ {L n : ℝ}, 0 < L → 0 < n → ∀ J : ℕ,
    ∃ hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2,
    ∃ hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2),
    ∀ {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ), Monotone v → ∀ i : Fin d,
    let δ := dyadicRadius L n
    let η := fun j : ℕ => ηstar/(2+(j:ℝ))^2
    let lam := fun j : ℕ => scoreLambda CG r (η j)
    (∀ j t, (∑ g, scoreWeights r (η j) (lam j) (hη j) (hlam j).le
      (smoothedProbability (Cdf.cdf δ j) b v t) g ≤ 5) ∧
      scoreWeightTraceOther r (η j) (lam j) (hη j) (hlam j).le
        (smoothedProbability (Cdf.cdf δ j) b v t) ≤ 5*lam j) ∧
    (∑ j ∈ Finset.range J, n*(1+(j:ℝ))*√(δ (j+1)) *
      ∫ t, scoreWeightedSquare (scoreWeights r (η j) (lam j) (hη j) (hlam j).le
        (smoothedProbability (Cdf.cdf δ j) b v t))
        (chartScoreColumn (Cdf.cdf δ j) b v r (η j) (lam j) (hη j) (hlam j).le i t)) ≤
    C * n^(3/2:ℝ)/√L * (1+dist (b i.castSucc) (b i.succ))^2 := by
  let CG := scoreCG c
  obtain ⟨hCG,hcol⟩ := chartScoreColumnEstimate_fixed c
  refine ⟨hCG,?_⟩
  intro ηstar hηstar hηstarmax
  obtain ⟨C0,hC0,h0⟩ := hcol ηstar hηstar hηstarmax
  obtain ⟨C1,hC1,h1⟩ := dyadicCurvatureEnergy 8
  refine ⟨256*C0*C1,by positivity,?_⟩
  intro G _ _ _ r hr hrow L n hL hn J
  let δ := dyadicRadius L n
  have hd (j : ℕ) : 0 < δ j := by unfold δ dyadicRadius; positivity
  have hd2 (j : ℕ) : 2*δ j ≤ δ (j+1) := by
    apply le_of_eq
    unfold δ dyadicRadius
    rw [pow_succ]
    ring
  let η := fun j : ℕ => ηstar/(2+(j:ℝ))^2
  let lam := fun j : ℕ => scoreLambda CG r (η j)
  have hη (j : ℕ) : 0 < η j := by dsimp [η]; positivity
  have hlam (j : ℕ) : 0 < lam j := (h0 G hr hrow δ hd hd2 j).choose_spec.choose
  refine ⟨hη,hlam,?_⟩
  intro d b v hv i
  let ell := 1+dist (b i.castSucc) (b i.succ)
  let e (j : ℕ) := ∫ t, scoreWeightedSquare (scoreWeights r (η j) (lam j) (hη j) (hlam j).le
      (smoothedProbability (Cdf.cdf δ j) b v t))
      (chartScoreColumn (Cdf.cdf δ j) b v r (η j) (lam j) (hη j) (hlam j).le i t)
  have he (j : ℕ) : e j ≤ 256*C0*(1+(j:ℝ))^8*ell^2/δ j := by
    have h := ((h0 G hr hrow δ hd hd2 j).choose_spec.choose_spec b v hv i).2
    refine h.trans ?_
    have hq : (2+(j:ℝ))^8 ≤ (2*(1+(j:ℝ)))^8 := pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) j]) 8
    rw [mul_pow] at hq
    norm_num at hq
    refine div_le_div_of_nonneg_right ?_ (hd j).le
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hC0) (sq_nonneg ell)]
  constructor
  · intro j t
    exact ((h0 G hr hrow δ hd hd2 j).choose_spec.choose_spec b v hv i).1 t
  change ∑ j ∈ Finset.range J, n*(1+(j:ℝ))*√(δ (j+1))*e j ≤ _
  calc ∑ j ∈ Finset.range J, n*(1+(j:ℝ))*√(δ (j+1))*e j ≤
      ∑ j ∈ Finset.range J, n*(1+(j:ℝ))*√(δ (j+1))*(256*C0*(1+(j:ℝ))^8*ell^2/δ j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (he j) (by positivity)
    _ = 256*C0*ell^2*(∑ j ∈ Finset.range J, n*(1+(j:ℝ))*√(δ (j+1))*((1+(j:ℝ))^8/δ j)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 256*C0*ell^2*(C1*n^(3/2:ℝ)/√L) := mul_le_mul_of_nonneg_left (h1 L n hL hn J) (by positivity)
    _ = _ := by dsimp [ell]; ring

theorem chartScoreDyadicEnergy (c : ℝ) : ∃ CG : ℝ, 0 < CG ∧ ∀ ηstar : ℝ,
    0 < ηstar → ηstar ≤ 1/1000 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G],
    ∀ {r : ℝ}, 1 ≤ r → (∀ j : G, ∑ i, scoreMatrix r i j ≤ Real.exp (c*r)) →
    ∀ {L n : ℝ}, 0 < L → 0 < n → ∀ J : ℕ,
    ∃ hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2,
    ∃ hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2),
    ∀ {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ), Monotone v → ∀ i : Fin d,
    let δ := dyadicRadius L n
    let η := fun j : ℕ => ηstar/(2+(j:ℝ))^2
    let lam := fun j : ℕ => scoreLambda CG r (η j)
    (∀ j t, (∑ g, scoreWeights r (η j) (lam j) (hη j) (hlam j).le
      (smoothedProbability (Cdf.cdf δ j) b v t) g ≤ 5) ∧
      scoreWeightTraceOther r (η j) (lam j) (hη j) (hlam j).le
        (smoothedProbability (Cdf.cdf δ j) b v t) ≤ 5*lam j) ∧
    (∑ j ∈ Finset.range J, n*(1+(j:ℝ))*√(δ (j+1)) *
      ∫ t, scoreWeightedSquare (scoreWeights r (η j) (lam j) (hη j) (hlam j).le
        (smoothedProbability (Cdf.cdf δ j) b v t))
        (chartScoreColumn (Cdf.cdf δ j) b v r (η j) (lam j) (hη j) (hlam j).le i t)) ≤
    C * n^(3/2:ℝ)/√L * (1+dist (b i.castSucc) (b i.succ))^2 := by
  exact ⟨scoreCG c,chartScoreDyadicEnergy_fixed c⟩


section ChartCurvature

variable {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]
  [MeasurableSpace G] [MeasurableSingletonClass G]

def chartCurvatureColumns {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2)) :
    Fin (J+1) → Fin d → ℝ → G → ℝ :=
  Fin.lastCases (terminalChartColumn (Cdf.cdf (dyadicRadius L n) J) b v r)
    (fun j => chartScoreColumn (Cdf.cdf (dyadicRadius L n) j.val) b v r _ _ (hη j.val) (hlam j.val).le)

def chartCurvatureMatrices (r : ℝ) (J : ℕ) : Fin (J+1) → G → G → ℝ :=
  fun j g h => if j.val < J then scoreMatrix r g h else if g=h then 1 else 0

theorem chartCurvatureExterior_fixed (c ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/32) :
    let CG := scoreCG c; ∃ H : ℝ, 0 < CG ∧ 0 ≤ H ∧ ∀ ηstar : ℝ, 0 < ηstar → ηstar ≤ 1/1000 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G] [MeasurableSpace G] [MeasurableSingletonClass G],
    ∀ {r : ℝ}, 1 ≤ r → (∀ j : G, ∑ i, scoreMatrix r i j ≤ Real.exp (c*r)) →
    (∀ g : G, (Finset.univ.filter fun h => dist g h < 4*r).card ≤ N) →
    ∀ {L n : ℝ}, 0 < L → 0 < n → ∀ J : ℕ,
    (1/64:ℝ) ≤ dyadicRadius L n J → dyadicRadius L n J ≤ 1/32 →
    ∃ hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2,
    ∃ hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2),
    ∀ {m d : ℕ} (b : Fin (m+1) → G) (v : Fin m → ℝ), Monotone v →
    ∀ (idx : ℤ → Fin m) (I : Finset ℤ), I.card = 2*d → ∀ (s : Fin d → ℝ) (τ : ℝ), |τ| ≤ 1 →
      |(List.ofFn fun t => Gr.twoForm (cutCurvatureEntry (chartCurvatureKernels L n ρ J (s t) τ)
        (chartCurvatureMatrices r J) (fun j i => chartCurvatureColumns b v r L n CG ηstar J hη hlam j (idx i)))).prod I| ≤
      (H * (I.card:ℝ)^(1/2:ℝ))^d * ∏ i ∈ I, (√(C*n^(3/2:ℝ)/√L+D*n^(9/8:ℝ)) *
        (1+dist (b (idx i).castSucc) (b (idx i).succ))) := by
  classical
  let CG := scoreCG c
  obtain ⟨hCG,hE⟩ := chartScoreDyadicEnergy_fixed c
  let B := (ρ*Cdf.bumpSquareMass)⁻¹
  let S := ∑' j : ℕ, (1:ℝ)/(1+(j:ℝ))^2
  have hB : 0 ≤ B := inv_nonneg.mpr (mul_nonneg hρ.le Cdf.bumpSquareMass_pos.le)
  have hS : 0 ≤ S := tsum_nonneg (fun _ => by positivity)
  have hs : Summable (fun j : ℕ => (1:ℝ)/(1+(j:ℝ))^2) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa [Nat.cast_add,add_comm] using h
  let H := √(100*B^2*S + 4*ρ*B^2)
  refine ⟨H,hCG,Real.sqrt_nonneg _,?_⟩
  intro ηstar hηs hηsmax
  obtain ⟨C,hC,hE'⟩ := hE ηstar hηs hηsmax
  refine ⟨C,hC,?_⟩
  intro N
  let Q : ℝ := max 1 N
  have hQ : 0 < Q := zero_lt_one.trans_le (le_max_left _ _)
  have hQN : (N:ℝ) ≤ Q := le_max_right _ _
  obtain ⟨C1,hC1,hE1⟩ := terminalColumnEnergy N
  refine ⟨Q*C1,mul_nonneg hQ.le hC1,?_⟩
  intro G _ _ _ _ _ r hr hrow hball L n hL hn J hJ0 hJ1
  obtain ⟨hη,hlam,henergy⟩ := hE' G hr hrow hL hn J
  refine ⟨hη,hlam,?_⟩
  intro m d b v hv idx I hI s τ hτ
  let δ := dyadicRadius L n
  let Δ := chartWindowRadius L n ρ J
  let η := fun j : ℕ => ηstar/(2+(j:ℝ))^2
  let lam := fun j : ℕ => scoreLambda CG r (η j)
  let ell := fun i : ℤ => 1+dist (b (idx i).castSucc) (b (idx i).succ)
  let X : Fin (J+1) → ℤ → ℝ → G → ℝ := fun j i => chartCurvatureColumns b v r L n CG ηstar J hη hlam j (idx i)
  let M := chartCurvatureMatrices (G:=G) r J
  let w : Fin (J+1) → ℝ → G → ℝ := Fin.lastCases
    (fun t => terminalWeight r (smoothedProbability (Cdf.cdf δ J) b v t))
    (fun j t => scoreWeights r (η j.val) (lam j.val) (hη _) (hlam _).le (smoothedProbability (Cdf.cdf δ j.val) b v t))
  let q (j : Fin J) := (1+(j.val:ℝ))*√(δ (j.val+1))
  let a : Fin (J+1) → ℝ := Fin.lastCases (Q*n^(9/8:ℝ)) (fun j => n*q j)
  let K (s' : Fin d) : Fin (J+1) → ℝ → ℝ → ℝ := Fin.lastCases
    (shiftedScaledCurvatureKernel Δ (J+1) J (s s') τ Q)
    (fun j => shiftedScaledCurvatureKernel Δ (J+1) j.val (s s') τ (q j))
  let E := C*n^(3/2:ℝ)/√L + Q*C1*n^(9/8:ℝ)
  have hdelta (j : ℕ) : 0 < δ j := by unfold δ dyadicRadius; positivity
  have hdelta2 (j : ℕ) : 2*δ j ≤ δ (j+1) := le_of_eq (dyadicRadius_succ L n j).symm
  have hΔ (j : ℕ) : 0 < Δ j := chartWindowRadius_pos hL hn hρ J j
  have hw0 (j t g) : 0 ≤ w j t g := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [w,Fin.lastCases_last,terminalWeight]
      split_ifs <;> norm_num
    · simp only [w,Fin.lastCases_castSucc,scoreWeights]
      exact div_nonneg (scoreFunction_monotone (hη _) (hlam _).le).deriv_nonneg (hlam _).le
  have hwterm (t : ℝ) : ∑ g,w (Fin.last J) t g ≤ N := by
    let F := Cdf.cdf δ J
    let μ := smoothedProbability F b v t
    have hF := Cdf.cdf_dist' hdelta J
    have h := highScoreCentres_card (zero_lt_one.trans_le hr) μ
      (smoothedProbability_nonneg F hF.mono hF.nonneg hF.le_one b v hv t) (smoothedProbability_mass F b v t) N hball
    have he : (∑ g,terminalWeight r μ g) = ((Finset.univ.filter fun g => g ∈ highScoreCentres r μ).card:ℝ) := by
      simp [terminalWeight,highScoreCentres]
      congr
    simp only [w,Fin.lastCases_last]
    change ∑ g,terminalWeight r μ g ≤ _
    rw [he]
    exact_mod_cast h
  have hwmeas (j g) : Measurable (fun t => w j t g) := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [w,Fin.lastCases_last]
      have hc := smoothedProbability_continuous (Cdf.cdf δ J) (Cdf.cdf_smooth hdelta J).continuous b v
      have hm := (continuous_apply g).comp ((scoreMatrix r).mulVecLin.toContinuousLinearMap.continuous.comp hc)
      unfold terminalWeight
      exact measurable_const.piecewise (measurableSet_lt measurable_const hm.measurable) measurable_const
    · simp only [w,Fin.lastCases_castSucc]
      exact (scoreWeights_continuous r _ _ (hη _) (hlam _).le _
        (smoothedProbability_continuous _ (Cdf.cdf_smooth hdelta k.val).continuous b v) g).measurable
  have hX0 (j i t g) : w j t g = 0 → X j i t g = 0 := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [w,X,chartCurvatureColumns,Fin.lastCases_last]
      intro hz
      rw [terminalChartColumn_eq _ ((Cdf.cdf_smooth hdelta J).differentiable (by simp))]
      apply terminalDerivative_zero
      intro hg
      simp [terminalWeight] at hz
      exact (not_lt_of_ge hz) hg
    · simp only [w,X,chartCurvatureColumns,Fin.lastCases_castSucc]
      exact chartScoreColumn_zero_weight _ ((Cdf.cdf_smooth hdelta k.val).differentiable (by simp)) b v r _ _ (hη _) (hlam _) _ _ _
  have hX (j i) : MemLp (cutNormalizedColumn (w j) (X j i)) 2 cutKernelMeasure := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [w,X,chartCurvatureColumns,Fin.lastCases_last]
      exact terminalChartColumn_memLp _ (Cdf.cdf_dist' hdelta J) ((Cdf.cdf_smooth hdelta J).of_le (by simp)) b v hv
        (zero_lt_one.trans_le hr) N hball (idx i) (cdf_shift_square_integrable hdelta hdelta2 J (v (idx i)))
    · simp only [w,X,chartCurvatureColumns,Fin.lastCases_castSucc]
      exact chartScoreColumn_memLp _ ((Cdf.cdf_smooth hdelta k.val).of_le (by simp)) b v
        (zero_lt_one.trans_le hr) (hη _) (hlam _) (idx i) (cdf_shift_square_integrable hdelta hdelta2 k.val (v (idx i)))
        5 (by norm_num) (fun t => (((henergy b v hv (idx i)).1 k.val t).2))
  have ha (j : Fin (J+1)) : 0 < a j := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [a,Fin.lastCases_last]
      positivity
    · simp only [a,Fin.lastCases_castSucc,q]
      exact mul_pos hn (mul_pos (by positivity) (Real.sqrt_pos.2 (hdelta _)))
  have hM (j g h) : |M j g h| ≤ 1 := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [M,chartCurvatureMatrices]
      split_ifs <;> norm_num
    · simp [M,chartCurvatureMatrices,show k.val < J from k.isLt,abs_of_nonneg (scoreMatrix_nonneg _ _ _),scoreMatrix_le_one]
  have hKterm (s' : Fin d) : MemLp (cutWeightedKernel (K s' (Fin.last J)) (M (Fin.last J)) (w (Fin.last J))) 2
        (cutKernelMeasure.prod cutKernelMeasure) ∧
      ∫ z, (cutWeightedKernel (K s' (Fin.last J)) (M (Fin.last J)) (w (Fin.last J)) z)^2
        ∂(cutKernelMeasure.prod cutKernelMeasure) ≤ 4*ρ*B^2 := by
    have h := shiftedScaledCurvatureKernel_L2 hΔ (J+1) J (by omega)
      (chartWindowRadius_window hL hn hρ hρ' J hJ1 J (by omega)) (s s') τ Q hτ hQ (M (Fin.last J)) (hM _) (w (Fin.last J))
      (hw0 _) (hwmeas _) Q hQ.le (fun t => (hwterm t).trans hQN)
    simp only [K,Fin.lastCases_last]
    refine ⟨h.1,h.2.trans_eq ?_⟩
    have he : Δ (J+1) = ρ := by simp [Δ,chartWindowRadius]
    rw [he]
    dsimp [B]
    field_simp [ne_of_gt hQ]
  have hKmid (s' : Fin d) (j : Fin J) : MemLp (cutWeightedKernel (K s' j.castSucc) (M j.castSucc) (w j.castSucc)) 2
        (cutKernelMeasure.prod cutKernelMeasure) ∧
      ∫ z, (cutWeightedKernel (K s' j.castSucc) (M j.castSucc) (w j.castSucc) z)^2
        ∂(cutKernelMeasure.prod cutKernelMeasure) ≤ 100*B^2/(1+(j.val:ℝ))^2 := by
    have h := shiftedScaledCurvatureKernel_intermediate hΔ (J+1) j.val (by omega)
      (chartWindowRadius_window hL hn hρ hρ' J hJ1 j.val (by omega)) (s s') τ hτ (M j.castSucc) (hM _) (w j.castSucc)
      (hw0 _) (hwmeas _) 5 (by norm_num) (fun t => by simpa [w] using ((henergy b v hv (idx 0)).1 j.val t).1)
    have hΔj : Δ (j.val+1)=δ (j.val+1) := by simp [Δ,chartWindowRadius,δ,show j.val+1≤J by omega]
    have he : Δ (J+1) = ρ := by simp [Δ,chartWindowRadius]
    rw [hΔj,he] at h
    simp only [K,Fin.lastCases_castSucc,q]
    refine ⟨h.1,h.2.trans_eq ?_⟩
    dsimp [B]
    ring
  have hK (s' j) : MemLp (cutWeightedKernel (K s' j) (M j) (w j)) 2 (cutKernelMeasure.prod cutKernelMeasure) := by
    refine Fin.lastCases (hKterm s').1 (fun k => (hKmid s' k).1) j
  have hHS (s' : Fin d) : ∑ j, ∫ z, (cutWeightedKernel (K s' j) (M j) (w j) z)^2
      ∂(cutKernelMeasure.prod cutKernelMeasure) ≤ H^2 := by
    rw [Fin.sum_univ_castSucc,show H^2=100*B^2*S+4*ρ*B^2 from Real.sq_sqrt (by positivity)]
    refine add_le_add (le_trans (Finset.sum_le_sum fun j _ => (hKmid s' j).2) ?_) (hKterm s').2
    simp_rw [div_eq_mul_inv]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => ((1+(k:ℝ))^2)⁻¹)]
    simpa only [one_div,S] using hs.sum_le_tsum (Finset.range J) (fun _ _ => by positivity)
  have hEnergy (i : ℤ) (hi : i ∈ I) : ∑ j, a j * ∫ t, ∑ g, (X j i t g)^2 / w j t g ≤ (√E*ell i)^2 := by
    have hE0 : 0 ≤ E := by dsimp [E]; positivity
    rw [Fin.sum_univ_castSucc,mul_pow,Real.sq_sqrt hE0]
    have hmid : ∑ j : Fin J, a j.castSucc * ∫ t, ∑ g, (X j.castSucc i t g)^2 / w j.castSucc t g ≤ C*n^(3/2:ℝ)/√L*(ell i)^2 := by
      simp only [a,X,w,chartCurvatureColumns,Fin.lastCases_castSucc,q]
      let f (j : ℕ) := n*(1+(j:ℝ))*√(δ (j+1))*∫ t, scoreWeightedSquare
        (scoreWeights r (η j) (lam j) (hη _) (hlam _).le (smoothedProbability (Cdf.cdf δ j) b v t))
        (chartScoreColumn (Cdf.cdf δ j) b v r (η j) (lam j) (hη j) (hlam j).le (idx i) t)
      have he : (∑ j : Fin J, n*((1+(j.val:ℝ))*√(δ (j.val+1)))*∫ t,
          ∑ g, (chartScoreColumn (Cdf.cdf δ j.val) b v r (η j.val) (lam j.val) (hη j.val) (hlam j.val).le (idx i) t g)^2 /
          scoreWeights r (η j.val) (lam j.val) (hη _) (hlam _).le (smoothedProbability (Cdf.cdf δ j.val) b v t) g) = ∑ j : Fin J,f j.val := by
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold f scoreWeightedSquare
        ring
      rw [he,Fin.sum_univ_eq_sum_range f]
      exact (henergy b v hv (idx i)).2
    have ht : a (Fin.last J) * ∫ t, ∑ g, (X (Fin.last J) i t g)^2 / w (Fin.last J) t g ≤ Q*n^(9/8:ℝ)*(C1*(ell i)^2) := by
      simp only [a,X,w,chartCurvatureColumns,Fin.lastCases_last]
      exact mul_le_mul_of_nonneg_left (hE1 G hr hball δ hdelta hdelta2 J hJ0 b v hv (idx i)) (by positivity)
    refine (add_le_add hmid ht).trans_eq ?_
    dsimp [E]
    ring
  have hscale (s' : Fin d) (j : Fin (J+1)) (t u : ℝ) : a j*K s' j t u = chartCurvatureKernels L n ρ J (s s') τ j t u := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [a,K,chartCurvatureKernels,Fin.lastCases_last,shiftedScaledCurvatureKernel,div_one]
      dsimp [Δ]
      field_simp [ne_of_gt hQ]
    · simp only [a,K,chartCurvatureKernels,Fin.lastCases_castSucc,shiftedScaledCurvatureKernel,div_one]
      dsimp [Δ]
      have hq : 0 < q k := mul_pos (by positivity) (Real.sqrt_pos.2 (hdelta _))
      field_simp [ne_of_gt hq]
  have he (s' : Fin d) : (fun j t u => a j*K s' j t u) = chartCurvatureKernels L n ρ J (s s') τ := by funext j t u; exact hscale _ _ _ _
  have h := scaledCutCurvatureExterior I hI K M w X a ha hw0 hX0 hX hK (fun i => √E*ell i)
    (fun i _ => by unfold ell; positivity) hEnergy (Real.sqrt_nonneg _) hHS
  simp_rw [he] at h
  exact h

theorem chartCurvatureExterior (c ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/32) :
    ∃ CG H : ℝ, 0 < CG ∧ 0 ≤ H ∧ ∀ ηstar : ℝ, 0 < ηstar → ηstar ≤ 1/1000 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∃ D : ℝ, 0 ≤ D ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G] [MeasurableSpace G] [MeasurableSingletonClass G],
    ∀ {r : ℝ}, 1 ≤ r → (∀ j : G, ∑ i, scoreMatrix r i j ≤ Real.exp (c*r)) →
    (∀ g : G, (Finset.univ.filter fun h => dist g h < 4*r).card ≤ N) →
    ∀ {L n : ℝ}, 0 < L → 0 < n → ∀ J : ℕ,
    (1/64:ℝ) ≤ dyadicRadius L n J → dyadicRadius L n J ≤ 1/32 →
    ∃ hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2,
    ∃ hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2),
    ∀ {m d : ℕ} (b : Fin (m+1) → G) (v : Fin m → ℝ), Monotone v →
    ∀ (idx : ℤ → Fin m) (I : Finset ℤ), I.card = 2*d → ∀ (s : Fin d → ℝ) (τ : ℝ), |τ| ≤ 1 →
      |(List.ofFn fun t => Gr.twoForm (cutCurvatureEntry (chartCurvatureKernels L n ρ J (s t) τ)
        (chartCurvatureMatrices r J) (fun j i => chartCurvatureColumns b v r L n CG ηstar J hη hlam j (idx i)))).prod I| ≤
      (H * (I.card:ℝ)^(1/2:ℝ))^d * ∏ i ∈ I, (√(C*n^(3/2:ℝ)/√L+D*n^(9/8:ℝ)) *
        (1+dist (b (idx i).castSucc) (b (idx i).succ))) := by
  exact ⟨scoreCG c,chartCurvatureExterior_fixed c ρ hρ hρ'⟩


end ChartCurvature

theorem curvatureVectorScale (C : ℝ) (_hC : 0 ≤ C) (D : ℕ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      C * (n : ℝ) ^ (3 / 2 : ℝ) / √(L : ℝ) + D L * (n : ℝ) ^ (9 / 8 : ℝ) ≤
        (ε * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
  have h1 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h1.eventually_ge_atTop (2 * C / ε ^ 2), eventually_ge_atTop 1] with L hL hL1
  filter_upwards [h2.eventually_ge_atTop (2 * D L / ε ^ 2), eventually_ge_atTop 1] with n hn hn1
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hL' : C / √(L : ℝ) ≤ ε ^ 2 / 2 := by
    simp only [Function.comp_apply, ← Real.sqrt_eq_rpow] at hL
    rw [div_le_iff₀ (Real.sqrt_pos.2 hL0)]
    have := (div_le_iff₀ (sq_pos_of_pos hε)).1 hL
    linarith
  have hn' : D L ≤ ε ^ 2 / 2 * (n : ℝ) ^ (3 / 8 : ℝ) := by
    simp only [Function.comp_apply] at hn
    have := (div_le_iff₀ (sq_pos_of_pos hε)).1 hn
    linarith
  have he : (n : ℝ) ^ (3 / 8 : ℝ) * (n : ℝ) ^ (9 / 8 : ℝ) =
      (n : ℝ) ^ (3 / 2 : ℝ) := by rw [← Real.rpow_add hn0]; norm_num
  have hb : (ε * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = ε ^ 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hn0.le]; norm_num
  calc C * (n : ℝ) ^ (3 / 2 : ℝ) / √(L : ℝ) + D L * (n : ℝ) ^ (9 / 8 : ℝ)
      = C / √(L : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) + D L * (n : ℝ) ^ (9 / 8 : ℝ) := by ring
    _ ≤ (ε ^ 2 / 2) * (n : ℝ) ^ (3 / 2 : ℝ) +
        (ε ^ 2 / 2 * (n : ℝ) ^ (3 / 8 : ℝ)) * (n : ℝ) ^ (9 / 8 : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right hL' (by positivity))
        (mul_le_mul_of_nonneg_right hn' (by positivity))
    _ = _ := by rw [mul_assoc, he, hb]; ring

theorem dyadicRadius_exists {L n : ℝ} (hL : 0 < L) (hn : 0 < n) (hstart : L/n ≤ 1/32) :
    ∃ J : ℕ, (1/64:ℝ) < dyadicRadius L n J ∧ dyadicRadius L n J ≤ 1/32 := by
  classical
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (n/(32*L)) (by norm_num : (1:ℝ)<2)
  have hm' : 1/32 < dyadicRadius L n m := by
    unfold dyadicRadius
    rw [lt_div_iff₀ hn]
    rw [div_lt_iff₀ (by positivity : 0 < 32*L)] at hm
    linarith
  have hEx : ∃ j, 1/32 < dyadicRadius L n j := ⟨m,hm'⟩
  let J0 := Nat.find hEx
  have hJ0 : 1/32 < dyadicRadius L n J0 := Nat.find_spec hEx
  have hJpos : 0 < J0 := by
    by_contra! h
    have hz : J0=0 := by omega
    rw [hz] at hJ0
    simp [dyadicRadius] at hJ0
    linarith
  refine ⟨J0-1,?_,?_⟩
  · rw [show J0=(J0-1)+1 by omega,dyadicRadius_succ] at hJ0
    linarith
  · exact le_of_not_gt (Nat.find_min hEx (by omega : J0-1<J0))

section ChartCurvatureLimit

theorem chartCurvatureExteriorLimit_fixed (c ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/32) :
    let CG := scoreCG c; ∃ Cext : ℝ, 0 < CG ∧ 0 ≤ Cext ∧ ∀ ηstar : ℝ, 0 < ηstar → ηstar ≤ 1/1000 →
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ → ℕ,
    ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∃ J : ℕ, (1/64:ℝ) < dyadicRadius L n J ∧ dyadicRadius L n J ≤ 1/32 ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G] [MeasurableSpace G] [MeasurableSingletonClass G],
    let r := (L:ℝ)^2
    (∀ j : G, ∑ i, scoreMatrix r i j ≤ Real.exp (c*r)) →
    (∀ g : G, (Finset.univ.filter fun h => dist g h < 4*r).card ≤ N L) →
    ∃ hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2,
    ∃ hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2),
    ∀ {m d : ℕ} (b : Fin (m+1) → G) (v : Fin m → ℝ), Monotone v →
    ∀ (idx : ℤ → Fin m) (I : Finset ℤ), I.card = 2*d → ∀ (s : Fin d → ℝ) (τ : ℝ), |τ| ≤ 1 →
      |(List.ofFn fun t => Gr.twoForm (cutCurvatureEntry (chartCurvatureKernels L n ρ J (s t) τ)
        (chartCurvatureMatrices r J) (fun j i => chartCurvatureColumns b v r L n CG ηstar J hη hlam j (idx i)))).prod I| ≤
      (Cext*ε*(n:ℝ)^(3/4:ℝ)*(I.card:ℝ)^(1/4:ℝ))^I.card * ∏ i ∈ I, (1+dist (b (idx i).castSucc) (b (idx i).succ)) := by
  classical
  let CG := scoreCG c
  obtain ⟨H,hCG,hH,hE⟩ := chartCurvatureExterior_fixed c ρ hρ hρ'
  refine ⟨√H,hCG,Real.sqrt_nonneg _,?_⟩
  intro ηstar hηs hηsmax ε hε N
  obtain ⟨C,hC,hE'⟩ := hE ηstar hηs hηsmax
  choose D hD hED using hE'
  filter_upwards [curvatureVectorScale C hC (fun L => D (N L)) ε hε, eventually_ge_atTop 1] with L hL hL1
  filter_upwards [hL,eventually_ge_atTop (32*L)] with n hE2 hn1
  have hL0 : (0:ℝ) < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hn0 : (0:ℝ) < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hstart : (L:ℝ)/n ≤ 1/32 := by
    rw [div_le_iff₀ hn0]
    have hh : 32*(L:ℝ) ≤ n := by exact_mod_cast hn1
    linarith
  obtain ⟨J,hJ0,hJ1⟩ := dyadicRadius_exists hL0 hn0 hstart
  refine ⟨J,hJ0,hJ1,?_⟩
  intro G _ _ _ _ _
  let r := (L:ℝ)^2
  change _ → _ → _
  intro hrow hball
  have hr : 1 ≤ r := one_le_pow₀ (by exact_mod_cast hL1)
  obtain ⟨hη,hlam,hbound⟩ := hED (N L) G hr hrow hball hL0 hn0 J hJ0.le hJ1
  refine ⟨hη,hlam,?_⟩
  intro m d b v hv idx I hI s τ hτ
  let ell (i : ℤ) := 1+dist (b (idx i).castSucc) (b (idx i).succ)
  let A := ε*(n:ℝ)^(3/4:ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsqrt := Real.sqrt_le_sqrt hE2
  rw [Real.sqrt_sq hA] at hsqrt
  refine (hbound b v hv idx I hI s τ hτ).trans ?_
  have hp : ∏ i ∈ I, (√(C*(n:ℝ)^(3/2:ℝ)/√(L:ℝ)+D (N L)*(n:ℝ)^(9/8:ℝ))*ell i) ≤ ∏ i ∈ I, A*ell i := by
    refine Finset.prod_le_prod₀ (fun _ _ => by unfold ell; positivity) fun i _ => mul_le_mul_of_nonneg_right hsqrt (by unfold ell; positivity)
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (H*(I.card:ℝ)^(1/2:ℝ))^d)).trans_eq ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const]
  have hs : ((I.card:ℝ)^(1/4:ℝ))^2 = (I.card:ℝ)^(1/2:ℝ) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg I.card)]
    norm_num
  rw [← hs,← Real.sq_sqrt hH,← mul_pow,← pow_mul,← hI]
  dsimp [A,ell]
  rw [Real.sqrt_sq (Real.sqrt_nonneg H)]
  ring

theorem chartCurvatureExteriorLimit (c ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1/32) :
    ∃ CG Cext : ℝ, 0 < CG ∧ 0 ≤ Cext ∧ ∀ ηstar : ℝ, 0 < ηstar → ηstar ≤ 1/1000 →
    ∀ ε : ℝ, 0 < ε → ∀ N : ℕ → ℕ,
    ∀ᶠ L : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∃ J : ℕ, (1/64:ℝ) < dyadicRadius L n J ∧ dyadicRadius L n J ≤ 1/32 ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G] [MeasurableSpace G] [MeasurableSingletonClass G],
    let r := (L:ℝ)^2
    (∀ j : G, ∑ i, scoreMatrix r i j ≤ Real.exp (c*r)) →
    (∀ g : G, (Finset.univ.filter fun h => dist g h < 4*r).card ≤ N L) →
    ∃ hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2,
    ∃ hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2),
    ∀ {m d : ℕ} (b : Fin (m+1) → G) (v : Fin m → ℝ), Monotone v →
    ∀ (idx : ℤ → Fin m) (I : Finset ℤ), I.card = 2*d → ∀ (s : Fin d → ℝ) (τ : ℝ), |τ| ≤ 1 →
      |(List.ofFn fun t => Gr.twoForm (cutCurvatureEntry (chartCurvatureKernels L n ρ J (s t) τ)
        (chartCurvatureMatrices r J) (fun j i => chartCurvatureColumns b v r L n CG ηstar J hη hlam j (idx i)))).prod I| ≤
      (Cext*ε*(n:ℝ)^(3/4:ℝ)*(I.card:ℝ)^(1/4:ℝ))^I.card * ∏ i ∈ I, (1+dist (b (idx i).castSucc) (b (idx i).succ)) := by
  exact ⟨scoreCG c,chartCurvatureExteriorLimit_fixed c ρ hρ hρ'⟩


end ChartCurvatureLimit

section ChartBeta

variable {G : Type*} [Fintype G] [DecidableEq G] [PseudoMetricSpace G]

def chartCurvatureVelocity {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n CG ηstar : ℝ) (J : ℕ) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2)) : Fin (J+1) → ℝ → G → ℝ :=
  Fin.lastCases (fun t => deriv (fun u => terminalVector r (smoothedProbability (Cdf.cdf (dyadicRadius L n) J) b v u)) t)
    (fun j t => deriv (chartScoreField (Cdf.cdf (dyadicRadius L n) j.val) b v r _ _ (hη j.val) (hlam j.val).le) t)

def chartCurvatureBeta {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ)
    (r L n ρ CG ηstar : ℝ) (J : ℕ) (hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2)
    (hlam : ∀ j : ℕ, 0 < scoreLambda CG r (ηstar/(2+(j:ℝ))^2))
    (s τ : ℝ) (i : Fin d) : ℝ :=
  ∑ j : Fin (J+1), (Fin.lastCases (n^(9/8:ℝ)) (fun _ => n) j)*
    curvatureBetaPair (shiftedScaledCurvatureKernel (chartWindowRadius L n ρ J) (J+1) j.val s τ 1)
      (chartCurvatureMatrices r J j) (chartCurvatureColumns b v r L n CG ηstar J hη hlam j i)
      (chartCurvatureVelocity b v r L n CG ηstar J hη hlam j)

omit [Fintype G] [DecidableEq G] [PseudoMetricSpace G] in
theorem dyadicRadius_polynomial_sum (p : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {L n : ℝ}, 1 ≤ L → 0 < n → ∀ J, dyadicRadius L n J ≤ 1/32 →
    ∑ j ∈ Finset.range J, (2+(j:ℝ))^p ≤ C*n^(1/8:ℝ) := by
  let a := (2:ℝ)^(-1/8:ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha1 : ‖a‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_pos ha]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hs := summable_pow_mul_geometric_of_norm_lt_one (p+1) ha1
  let S := ∑' j : ℕ, (j:ℝ)^(p+1)*a^j
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨S/a,by positivity,?_⟩
  intro L n hL hn J hJ
  have hj : ∑ j ∈ Finset.range J, (2+(j:ℝ))^p ≤ ((J:ℝ)+1)^(p+1) := by
    calc _ ≤ ∑ _ ∈ Finset.range J, ((J:ℝ)+1)^p := Finset.sum_le_sum fun j hj =>
        pow_le_pow_left₀ (by positivity) (by have := Finset.mem_range.1 hj; exact_mod_cast (by omega : 2+j≤J+1)) p
      _ = (J:ℝ)*((J:ℝ)+1)^p := by simp
      _ ≤ _ := by rw [pow_succ]; nlinarith [pow_nonneg (show 0 ≤ (J:ℝ)+1 by positivity) p]
  have hS' : ((J:ℝ)+1)^(p+1)*a^(J+1) ≤ S := by
    have h := hs.sum_le_tsum {J+1} (fun _ _ => by positivity)
    simpa [Nat.cast_add] using h
  have hpow : a^J = ((2:ℝ)^J)^(-1/8:ℝ) := by
    unfold a
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2:ℝ)),← Real.rpow_natCast_mul (by norm_num : 0 ≤ (2:ℝ))]
    congr 1
    ring
  have hJ' : (2:ℝ)^J ≤ n := by
    unfold dyadicRadius at hJ
    rw [div_le_iff₀ hn] at hJ
    have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ (2:ℝ)^J by positivity)
    linarith
  have hpow' : n^(-1/8:ℝ) ≤ a^J := by rw [hpow]; exact Real.rpow_le_rpow_of_nonpos (by positivity) hJ' (by norm_num)
  have hSn : ((J:ℝ)+1)^(p+1)*a*n^(-1/8:ℝ) ≤ S := by
    refine (mul_le_mul_of_nonneg_left hpow' (by positivity : 0 ≤ ((J:ℝ)+1)^(p+1)*a)).trans ?_
    simpa [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hS'
  refine hj.trans ?_
  have hn' : 0 < n^(1/8:ℝ) := by positivity
  rw [show n^(-1/8:ℝ)=(n^(1/8:ℝ))⁻¹ by rw [← Real.rpow_neg hn.le]; congr 1; ring] at hSn
  rw [← div_eq_mul_inv,div_le_iff₀ hn'] at hSn
  rw [div_mul_eq_mul_div,mul_comm S _,le_div_iff₀ ha]
  simpa [mul_comm] using hSn

omit [Fintype G] [DecidableEq G] [PseudoMetricSpace G] in
theorem chartCurvatureBetaBound_fixed (c ρ : ℝ) (hρ : 0 < ρ) : let CG := scoreCG c; 0 < CG ∧
    ∀ ηstar : ℝ, 0 < ηstar → ηstar ≤ 1/1000 → ∀ (R : ℝ), 1 ≤ R → ∀ N : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G],
    (∀ j : G, ∑ i, scoreMatrix R i j ≤ Real.exp (c*R)) →
    (∀ g : G, (Finset.univ.filter fun h => dist g h < 4*R).card ≤ N) →
    ∀ {L n : ℝ}, 1 ≤ L → 0 < n → ∀ J : ℕ,
    (1/64:ℝ) ≤ dyadicRadius L n J → dyadicRadius L n J ≤ 1/32 →
    ∃ hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2,
    ∃ hlam : ∀ j : ℕ, 0 < scoreLambda CG R (ηstar/(2+(j:ℝ))^2),
    ∀ {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ), Monotone v →
    ∀ (s τ : ℝ), |τ| ≤ 1 → ∀ i : Fin d,
      |chartCurvatureBeta b v R L n ρ CG ηstar J hη hlam s τ i| ≤ C*n^(9/8:ℝ) := by
  classical
  let CG := scoreCG c
  obtain ⟨hCG,hE⟩ := chartScoreDyadicEnergy_fixed c
  refine ⟨hCG,?_⟩
  intro ηstar hηs hηsmax R hR N
  obtain ⟨C0,hC0,hB⟩ := hE ηstar hηs hηsmax
  obtain ⟨C1,hC1,hT⟩ := terminalChartColumn_mass N
  obtain ⟨S,hS,hS'⟩ := dyadicRadius_polynomial_sum 8
  let B := (ρ*Cdf.bumpSquareMass)⁻¹
  let lam0 := R*CG*(1/ηstar+1/ηstar^2)
  let Cmid := 3200*B*(Cdf.Cmu 1)^2*lam0^2
  let Clast := 4096*ρ*B*C1^2*(Cdf.Cmu 1)^2
  have hB0 : 0 ≤ B := inv_nonneg.mpr (mul_nonneg hρ.le Cdf.bumpSquareMass_pos.le)
  have hlam0 : 0 ≤ lam0 := by unfold lam0; positivity
  have hCm : 0 ≤ Cmid := by unfold Cmid; positivity
  have hCl : 0 ≤ Clast := by unfold Clast; positivity
  refine ⟨Cmid*S+Clast,by positivity,?_⟩
  intro G _ _ _ hrow hball L n hL hn J hJ0 hJ1
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨hη,hlam,henergy⟩ := hB G hR hrow hL0 hn J
  refine ⟨hη,hlam,?_⟩
  intro d b v hv s τ hτ i
  let δ := dyadicRadius L n
  let Δ := chartWindowRadius L n ρ J
  let η := fun j : ℕ => ηstar/(2+(j:ℝ))^2
  let lam := fun j : ℕ => scoreLambda CG R (η j)
  have hmu : 0 ≤ Cdf.Cmu 1 := Cdf.Cmu_nonneg 1
  have hlam0 (j : ℕ) : 0 ≤ lam j := (hlam j).le
  let X := fun j : Fin (J+1) => chartCurvatureColumns b v R L n CG ηstar J hη hlam j i
  let Y := chartCurvatureVelocity b v R L n CG ηstar J hη hlam
  let M := chartCurvatureMatrices (G:=G) R J
  let q := fun j : Fin (J+1) => shiftedScaledCurvatureKernel Δ (J+1) j.val s τ 1
  have hδ (j : ℕ) : 0 < δ j := by unfold δ dyadicRadius; positivity
  have hδ2 (j : ℕ) : 2*δ j ≤ δ (j+1) := le_of_eq (dyadicRadius_succ L n j).symm
  have hΔ (j : ℕ) : 0 < Δ j := chartWindowRadius_pos hL0 hn hρ J j
  have hΔlast : Δ (J+1)=ρ := by simp [Δ,chartWindowRadius]
  have hSup (j : Fin (J+1)) (t u : ℝ) : |q j t u| ≤ B := by
    have h := shiftedCurvatureKernel_bound hΔ j.isLt s τ hτ t u
    rwa [hΔlast] at h
  have hSupp (j : Fin (J+1)) (t u : ℝ) (h : 2*Δ (j.val+1) < |u-t|) : q j t u=0 := shiftedCurvatureKernel_support hΔ _ _ _ _ _ _ h
  have hM (j g h) : |M j g h| ≤ 1 := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [M,chartCurvatureMatrices]
      split_ifs <;> norm_num
    · simp [M,chartCurvatureMatrices,show k.val<J from k.isLt,abs_of_nonneg (scoreMatrix_nonneg _ _ _),scoreMatrix_le_one]
  have ht (t : ℝ) (j : ℕ) := (henergy b v hv i).1 j t
  have hmid (j : Fin J) : |curvatureBetaPair (q j.castSucc) (M j.castSucc) (X j.castSucc) (Y j.castSucc)| ≤ Cmid*(2+(j.val:ℝ))^8 := by
    let k := j.val
    have hmass := chartScoreColumn_mass b v hδ hδ2 k (hη k) (hlam k) i 5 (by norm_num) (fun t => (ht t k).1) (fun t => (ht t k).2)
    have hvel (t : ℝ) := chartScoreTimeDerivative_mass b v hv hδ k (hη k) (hlam k) 5 (by norm_num) (fun t => (ht t k).1) (fun t => (ht t k).2) t
    have hx : Integrable (fun t => absMass (X j.castSucc t)) := by simpa [X,chartCurvatureColumns,absMass,scoreMass] using hmass.1
    have hxb : ∫ t, absMass (X j.castSucc t) ≤ 40*lam k*Cdf.Cmu 1 := by simpa [X,chartCurvatureColumns,absMass,scoreMass,δ,k,lam,η,show (8:ℝ)*5=40 by norm_num] using hmass.2
    have hy (t : ℝ) : absMass (Y j.castSucc t) ≤ 5*lam k*Cdf.Cmu 1/δ k := by simpa [Y,chartCurvatureVelocity,absMass,scoreMass] using hvel t
    have hΔk : Δ (k+1)=δ (k+1) := by simp [k,Δ,chartWindowRadius,δ,show j.val+1≤J by omega]
    have h := curvatureBetaPair_bound (q j.castSucc) (M j.castSucc) (X j.castSucc) (Y j.castSucc)
      (Δ (k+1)) B (5*lam k*Cdf.Cmu 1/δ k) (hΔ _).le hB0 (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hlam0 k)) hmu) (hδ k).le) (hM _) hx hy (hSupp j.castSucc) (hSup _)
    rw [hΔk,show δ (k+1)=2*δ k from dyadicRadius_succ L n k] at h
    have hlambda : lam k ≤ lam0*(2+(k:ℝ))^4 := by
      have hh : lam k/R ≤ CG*(1/ηstar+1/ηstar^2)*(2+(k:ℝ))^4 := by
        simpa only [lam,η,Nat.cast_add,Nat.cast_one,show (1:ℝ)+((k:ℝ)+1)=2+(k:ℝ) by ring] using scoreLambda_dyadic_eta_bound hCG.le hR hηs (k+1)
      rw [div_le_iff₀ (zero_lt_one.trans_le hR)] at hh
      exact hh.trans_eq (by unfold lam0;ring)
    have hv0 : 0 ≤ 5*lam k*Cdf.Cmu 1/δ k := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hlam0 k)) hmu) (hδ k).le
    have hpos : 0 ≤ 8*(2*δ k)*B*(5*lam k*Cdf.Cmu 1/δ k) := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hδ k).le)) hB0) hv0
    refine h.trans ((mul_le_mul_of_nonneg_left hxb hpos).trans ?_)
    calc _ = 3200*B*(Cdf.Cmu 1)^2*(lam k)^2 := by field_simp [ne_of_gt (hδ k)]; ring
      _ ≤ _ := by
        have hl := pow_le_pow_left₀ (hlam k).le hlambda 2
        refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq ?_
        dsimp [Cmid,k]
        ring
  have hl : |curvatureBetaPair (q (Fin.last J)) (M (Fin.last J)) (X (Fin.last J)) (Y (Fin.last J))| ≤ Clast := by
    have hmass := hT G (zero_lt_one.trans_le hR) hball b v hv hδ hδ2 J i
    have hx : Integrable (fun t => absMass (X (Fin.last J) t)) := by simpa [X,chartCurvatureColumns,absMass,scoreMass] using hmass.1
    have hxb : ∫ t, absMass (X (Fin.last J) t) ≤ 8*C1*Cdf.Cmu 1 := by simpa [X,chartCurvatureColumns,absMass,scoreMass] using hmass.2.1
    have hy (t : ℝ) : absMass (Y (Fin.last J) t) ≤ C1*Cdf.Cmu 1/δ J := by simpa [Y,chartCurvatureVelocity,absMass,scoreMass] using hmass.2.2 t
    have h := curvatureBetaPair_bound (q (Fin.last J)) (M (Fin.last J)) (X (Fin.last J)) (Y (Fin.last J))
      (Δ (J+1)) B (C1*Cdf.Cmu 1/δ J) (hΔ _).le hB0 (by positivity) (hM _) hx hy (hSupp (Fin.last J)) (hSup _)
    rw [hΔlast] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hxb (by positivity)).trans ?_)
    have hJ : 1/δ J ≤ 64 := by rw [div_le_iff₀ (hδ J)]; linarith
    calc _ = 64*ρ*B*C1^2*(Cdf.Cmu 1)^2*(1/δ J) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hJ (by positivity)).trans_eq (by unfold Clast; ring)
  unfold chartCurvatureBeta
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,abs_mul,abs_of_nonneg hn.le,abs_of_nonneg (Real.rpow_nonneg hn.le _)]
  have he (j : Fin J) : n*|curvatureBetaPair (q j.castSucc) (M j.castSucc) (X j.castSucc) (Y j.castSucc)| ≤ n*(Cmid*(2+(j.val:ℝ))^8) := mul_le_mul_of_nonneg_left (hmid j) hn.le
  refine (add_le_add (Finset.sum_le_sum fun j _ => he j) (mul_le_mul_of_nonneg_left hl (by positivity))).trans ?_
  rw [← Finset.mul_sum,← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun k : ℕ => (2+(k:ℝ))^8)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hS' hL hn J hJ1) hCm) hn.le) le_rfl).trans_eq ?_
  rw [show n*(Cmid*(S*n^(1/8:ℝ)))=Cmid*S*(n*n^(1/8:ℝ)) by ring,show n*n^(1/8:ℝ)=n^(9/8:ℝ) by calc n*n^(1/8:ℝ) = n^(1:ℝ)*n^(1/8:ℝ) := by rw [Real.rpow_one]
       _ = _ := by rw [← Real.rpow_add hn]; norm_num]
  ring

omit [Fintype G] [DecidableEq G] [PseudoMetricSpace G] in
theorem chartCurvatureBetaBound (c ρ : ℝ) (hρ : 0 < ρ) : ∃ CG : ℝ, 0 < CG ∧
    ∀ ηstar : ℝ, 0 < ηstar → ηstar ≤ 1/1000 → ∀ (R : ℝ), 1 ≤ R → ∀ N : ℕ,
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (G : Type*) [Fintype G] [DecidableEq G] [PseudoMetricSpace G],
    (∀ j : G, ∑ i, scoreMatrix R i j ≤ Real.exp (c*R)) →
    (∀ g : G, (Finset.univ.filter fun h => dist g h < 4*R).card ≤ N) →
    ∀ {L n : ℝ}, 1 ≤ L → 0 < n → ∀ J : ℕ,
    (1/64:ℝ) ≤ dyadicRadius L n J → dyadicRadius L n J ≤ 1/32 →
    ∃ hη : ∀ j : ℕ, 0 < ηstar/(2+(j:ℝ))^2,
    ∃ hlam : ∀ j : ℕ, 0 < scoreLambda CG R (ηstar/(2+(j:ℝ))^2),
    ∀ {d : ℕ} (b : Fin (d+1) → G) (v : Fin d → ℝ), Monotone v →
    ∀ (s τ : ℝ), |τ| ≤ 1 → ∀ i : Fin d,
      |chartCurvatureBeta b v R L n ρ CG ηstar J hη hlam s τ i| ≤ C*n^(9/8:ℝ) := by
  exact ⟨scoreCG c,chartCurvatureBetaBound_fixed c ρ hρ⟩


end ChartBeta

theorem curvatureExteriorEstimate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} (I : Finset ℤ) (hI : I.card = 2 * d)
    (B : Fin d → E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (X : ℤ → E)
    (hAlt : ∀ a x, B a x x = 0) (hHS : ∀ a, HilbertSchmidtNormLE (B a) 1)
    (ell : ℤ → ℝ) (_hell : ∀ i ∈ I, 0 ≤ ell i) {ε n : ℝ} (_hε : 0 ≤ ε) (_hn : 0 ≤ n)
    (hX : ∀ i ∈ I, ‖X i‖ ≤ ε * n ^ (3 / 4 : ℝ) * ell i) :
    |exteriorProduct B X I| ≤
      (ε * n ^ (3 / 4 : ℝ) * (I.card : ℝ) ^ (1 / 4 : ℝ)) ^ I.card * ∏ i ∈ I, ell i := by
  have he := exterior_sqrt I hI B X hAlt hHS
  rw [sqrt_card_pow I hI] at he
  refine he.trans ?_
  calc (I.card : ℝ) ^ ((I.card : ℝ) / 4) * ∏ i ∈ I, ‖X i‖
      ≤ (I.card : ℝ) ^ ((I.card : ℝ) / 4) * ∏ i ∈ I, (ε * n ^ (3 / 4 : ℝ) * ell i) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hX) (by positivity)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      simp only [mul_pow]
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg I.card)]
      have h : (1 / 4 : ℝ) * I.card = (I.card : ℝ) / 4 := by ring
      rw [h]
      ring

theorem integratedCurvatureBetaPower (C ζ n : ℝ) (hC : 0 ≤ C) (hζ : 0 < ζ) (hn : 0 < n)
    (d : ℕ) (hd : 0 < d) :
    (C * n ^ (9 / 8 : ℝ) / √(d : ℝ)) ^ d ≤
       (ζ * n) ^ d * Real.exp ((C / ζ) ^ 2 * n ^ (1 / 4 : ℝ)) := by
  let z := (C / ζ) ^ 2 * n ^ (1 / 4 : ℝ)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have he : C * n ^ (9 / 8 : ℝ) / √(d : ℝ) = (ζ * n) * √(z / d) := by
    have hCζ : 0 ≤ C / ζ := div_nonneg hC hζ.le
    have h1 : √z = C / ζ * n ^ (1 / 8 : ℝ) := by
      rw [show z = (C / ζ)^2 * n ^ (1 / 4 : ℝ) from rfl, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hCζ, Real.sqrt_eq_rpow, ← Real.rpow_mul hn.le]
      norm_num
    rw [Real.sqrt_div hz, h1]
    have h2 : n ^ (9 / 8 : ℝ) = n * n ^ (1 / 8 : ℝ) := by
      calc n ^ (9 / 8 : ℝ) = n ^ (1 + 1 / 8 : ℝ) := by norm_num
        _ = _ := by rw [Real.rpow_add hn, Real.rpow_one]
    rw [h2]
    field_simp
  rw [he, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : (z / (d : ℝ)) ^ d ≤ Real.exp z := by
    rw [div_pow]
    refine le_trans ?_ (Real.pow_div_factorial_le_exp z hz d)
    gcongr
    exact_mod_cast Nat.factorial_le_pow d
  have h2 : (√(z / (d : ℝ))) ^ d = √((z / (d : ℝ)) ^ d) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ z / (d : ℝ))]
    congr 1
    ring
  rw [h2]
  refine (Real.sqrt_le_sqrt h1).trans ?_
  rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
  exact Real.exp_le_exp.mpr (by linarith)


theorem kernelLengthSeries (K ε : ℝ) (hK : 1 ≤ K) (hε : 0 < ε) : ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ∀ (ζ : ℝ) (n : ℕ),
    0 < ζ → ζ ≤ ζ₀ → 1 ≤ n →
      Summable (kernelLengthTerm K ζ n) ∧ ∑' m, kernelLengthTerm K ζ n m ≤ 3 * Real.exp (ε * n) ∧
      ∑' m, (if n ^ 2 < m then kernelLengthTerm K ζ n m else 0) ≤ 2 * (1 / 2 : ℝ) ^ (n ^ 2) := by
  have hK0 : 0 < K := by linarith
  have hmin : 0 < min 1 ε := lt_min one_pos hε
  refine ⟨min 1 ε / (16 * K), by positivity, fun ζ n hζ hζ0 hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hKζ : K * ζ ≤ min 1 ε / 16 := by
    have := mul_le_mul_of_nonneg_left hζ0 hK0.le
    refine this.trans_eq ?_
    field_simp
  have hKζ0 : 0 ≤ K * ζ := (mul_pos hK0 hζ).le
  have hterm : ∀ m, 0 ≤ kernelLengthTerm K ζ n m := fun m => by
    unfold kernelLengthTerm; positivity
  have hb : ∀ m, kernelLengthTerm K ζ n m ≤ (1 / 2) ^ m * Real.exp (ε * n) ∧
      (n ≤ m → kernelLengthTerm K ζ n m ≤ (1 / 2) ^ m) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ⟨?_, fun h => absurd h (by omega)⟩
      have : 1 ≤ Real.exp (ε * n) := Real.one_le_exp (by positivity)
      simpa [kernelLengthTerm] using this
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = n / m := ⟨_, rfl⟩
    have hx0 : 0 < x := by rw [hx]; positivity
    have hnx : (n : ℝ) = x * m := by rw [hx]; field_simp
    obtain ⟨b, hbdef⟩ : ∃ b : ℝ,
        b = Real.exp 1 * (K * ζ) * (x * (1 + 1 / x) ^ (1 / 4 : ℝ)) := ⟨_, rfl⟩
    have hb0 : 0 ≤ b := by rw [hbdef]; positivity
    have h1 : kernelLengthTerm K ζ n m ≤ b ^ m := by
      have e1 : kernelLengthTerm K ζ n m
          = (K * ζ * (n : ℝ) * (1 + m / n) ^ (1 / 4 : ℝ)) ^ m / m.factorial := by
        unfold kernelLengthTerm
        have h0 : (0 : ℝ) ≤ 1 + m / n := by positivity
        have : (1 + (m : ℝ) / n) ^ ((m : ℝ) / 4) = ((1 + (m : ℝ) / n) ^ (1 / 4 : ℝ)) ^ m := by
          rw [← Real.rpow_mul_natCast h0]; ring_nf
        rw [this, mul_pow (K * ζ * (n : ℝ)), mul_pow (K * ζ)]
        ring
      have e2 : K * ζ * (n : ℝ) * (1 + m / n) ^ (1 / 4 : ℝ) * Real.exp 1 = b * m := by
        have hw : 1 + (m : ℝ) / n = 1 + 1 / x := by rw [hx]; field_simp
        rw [hbdef, hw, hnx]
        ring
      have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
      rw [e1, div_le_iff₀ hfac]
      obtain ⟨y, hy⟩ : ∃ y : ℝ, y = K * ζ * (n : ℝ) * (1 + m / n) ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
      rw [← hy] at e2 ⊢
      have h3 : (m : ℝ) ^ m ≤ Real.exp m * m.factorial := by
        have := Real.pow_div_factorial_le_exp (x := (m : ℝ)) hm0.le m
        rwa [div_le_iff₀ hfac] at this
      have h4 : y ^ m * Real.exp m = b ^ m * (m : ℝ) ^ m := by
        rw [← mul_pow b, ← e2, mul_pow, Real.exp_one_pow]
      refine le_of_mul_le_mul_right ?_ (Real.exp_pos m)
      rw [h4, mul_assoc, mul_comm (m.factorial : ℝ)]
      exact mul_le_mul_of_nonneg_left h3 (pow_nonneg hb0 m)
    have he : Real.exp 1 * (K * ζ) ≤ 3 * (min 1 ε / 16) :=
      mul_le_mul Real.exp_one_lt_three.le hKζ hKζ0 (by norm_num)
    have he0 : 0 ≤ Real.exp 1 * (K * ζ) := mul_nonneg (Real.exp_nonneg _) hKζ0
    have hxbound : x * (1 + 1 / x) ^ (1 / 4 : ℝ) ≤ x + 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + 1 / x by linarith [show 0 ≤ 1 / x by positivity]) (show (1 / 4 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at h
      refine (mul_le_mul_of_nonneg_left h hx0.le).trans_eq ?_
      field_simp
    have hsmall : x ≤ 1 → b ≤ 1 / 2 := by
      intro hx1
      have h8 : x * (1 + 1 / x) ^ (1 / 4 : ℝ) ≤ 2 := hxbound.trans (by linarith)
      rw [hbdef]
      refine (mul_le_mul he h8 (by positivity) (by positivity)).trans ?_
      have := min_le_left 1 ε
      linarith
    have hlarge : 1 ≤ x → b ≤ Real.exp (ε * x) / 2 := by
      intro hx1
      have h8 : x * (1 + 1 / x) ^ (1 / 4 : ℝ) ≤ 2 * x := hxbound.trans (by linarith)
      have h9 : b ≤ 3 * (min 1 ε / 16) * (2 * x) := by
        rw [hbdef]
        exact mul_le_mul he h8 (by positivity) (by positivity)
      have h10 : min 1 ε * x ≤ ε * x := mul_le_mul_of_nonneg_right (min_le_right _ _) hx0.le
      have h11 := Real.add_one_le_exp (ε * x)
      have h12 : 0 ≤ min 1 ε * x := mul_nonneg hmin.le hx0.le
      nlinarith
    have hhalf : n ≤ m → kernelLengthTerm K ζ n m ≤ (1 / 2) ^ m := by
      intro h
      have : x ≤ 1 := by
        rw [hx, div_le_one hm0]; exact_mod_cast h
      exact h1.trans (pow_le_pow_left₀ hb0 (hsmall this) m)
    refine ⟨?_, hhalf⟩
    rcases le_or_gt n m with h | h
    · refine (hhalf h).trans (le_mul_of_one_le_right (by positivity) ?_)
      exact Real.one_le_exp (by positivity)
    · have : 1 ≤ x := by
        rw [hx, one_le_div hm0]; exact_mod_cast h.le
      refine (h1.trans (pow_le_pow_left₀ hb0 (hlarge this) m)).trans_eq ?_
      rw [div_pow, ← Real.exp_nat_mul, hnx, one_div_pow]
      rw [show (m : ℝ) * (ε * x) = ε * (x * m) by ring]
      ring
  have hg : Summable fun m : ℕ => (1 / 2 : ℝ) ^ m * Real.exp (ε * n) :=
    summable_geometric_two.mul_right _
  have hs : Summable (kernelLengthTerm K ζ n) := hg.of_nonneg_of_le hterm fun m => (hb m).1
  refine ⟨hs, ?_, ?_⟩
  · refine (hs.tsum_le_tsum (fun m => (hb m).1) hg).trans ?_
    rw [tsum_mul_right, tsum_geometric_two]
    have := (Real.exp_pos (ε * n)).le
    linarith
  · obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun m => if n ^ 2 < m then kernelLengthTerm K ζ n m else 0 :=
      ⟨_, rfl⟩
    have hfa : ∀ m, (if n ^ 2 < m then kernelLengthTerm K ζ n m else 0) = f m := fun m => by rw [hf]
    simp only [hfa]
    have hf0 : ∀ m, 0 ≤ f m := fun m => by
      rw [hf]; dsimp only; split_ifs; exacts [hterm m, le_rfl]
    have hfs : Summable f := hs.of_nonneg_of_le hf0 (fun m => by
      rw [hf]; dsimp only; split_ifs; exacts [le_rfl, hterm m])
    rw [← hfs.sum_add_tsum_nat_add (n ^ 2)]
    have h0 : ∑ i ∈ Finset.range (n ^ 2), f i = 0 := Finset.sum_eq_zero fun i hi => by
      have := Finset.mem_range.1 hi
      rw [hf]; dsimp only; rw [ite_eq_right (by omega)]
    rw [h0, zero_add]
    have hg2 : Summable fun i : ℕ => (1 / 2 : ℝ) ^ i * (1 / 2) ^ (n ^ 2) :=
      summable_geometric_two.mul_right _
    refine (((summable_nat_add_iff (n ^ 2)).2 hfs).tsum_le_tsum (fun i => ?_) hg2).trans_eq ?_
    · rw [hf]; dsimp only
      split_ifs with h
      · have : n ≤ i + n ^ 2 := by
          have := Nat.le_self_pow two_ne_zero n
          omega
        rw [← pow_add]
        exact (hb _).2 this
      · positivity
    · rw [tsum_mul_right, tsum_geometric_two]


end
end Novikov
