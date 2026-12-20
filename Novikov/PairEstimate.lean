module

public import Novikov.PairScale
public import Novikov.WeightedCoefficient

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Set Filter
open scoped ENNReal Topology Classical Matrix.Norms.Operator

variable {G : Type*} [SeminormedGroup G] {n c : ℕ} {κ γ H T ζ a D : ℝ}

def SmoothedWord.coefficientDegree (w : SmoothedWord G) := traceFactorWeight w.letters + w.outer

def SideCoefficientBounds (C : ChartConnection G) (κ γ H T ζ : ℝ) (n c : ℕ) : Prop :=
  ∀ (m : ℕ) (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G),
    SyntaxBound c q.word → NormalWord q.word → RegularTimes u →
      ∀ (hu : u ∈ orthant m) (ht : ∀ t, 2 ≤ IntegratedWords.sideTime q t u),
      totalTime u ≤ T → ∀ (t : Side) (i : RowIndex G),
        let w := kernelSide q u g hu ht t
        ∀ J : w.Monomial,
          RowCoefficientEstimate C w i J κ γ (totalLength g) H ζ m n w.coefficientDegree

variable {C : ChartConnection G} {l : RawSeries} {N : ℕ} {s : PositionField G N}
    {r loss : ℝ} {b : Option Side}

theorem pairEntryEstimate_of_side [Countable G] (hH : 1 ≤ H) (hκ : 0 ≤ κ)
    (ha : 4*κ ≤ a) (hn : 1 ≤ (n:ℝ)) (hζ : 1 ≤ ζ*n)
    (hl : KernelSyntax D T c l) (hq : ∀ m, ∀ q ∈ l m, NormalWord q.word)
    (hside : SideCoefficientBounds C κ γ H T ζ n c)
    (hlog : ∀ (x : WordPoint G l) (hx : x.active), x.2 ∈ timeSimplex x.1.1 T →
      ∀ i j, (b = some .x → s.leftBad r (x.side hx .x) x.increments.prod i) →
      (b = some .y → s.rightBad r (x.side hx .y) x.increments.prod j) →
      rowTransportLog C (x.side hx .x) i + rowTransportLog C (x.side hx .y) j ≤
        γ/8*n + κ/2*(inputVariation i j + 2*totalLength x.1.2.2) - loss) :
    PairEntryEstimate C (RowIndex.weight κ ζ n (pathVariation dist))
      s r b a (pairConstant H c) T ζ n (γ/4*n - loss) l := by
  intro x hreg hu hx i j hi hj I J
  have hsyntax := hl.words _ _ x.1.term_mem
  have hh := hside _ _ x.2 x.1.2.2 hsyntax (hq _ _ x.1.term_mem) hreg hx.1 hx.2 hu.2
  have hζ₀ : 0 < ζ := pos_of_mul_pos_left (zero_lt_one.trans_le hζ) (Nat.cast_nonneg _)
  have hf := lengthFactor_nonneg hζ₀.le (Nat.cast_nonneg (α:=ℝ) n) x.1.1
  have hpos : 0 ≤ pairMajorant a (pairConstant H c) ζ n (γ/4*n-loss) x := by
    have hc := zero_le_one.trans (pairConstant_ge_one hH c)
    unfold pairMajorant
    positivity
  by_cases hx₁ : (x.side hx .x).rowCoefficient C i I = 0
  · simpa [SmoothedWord.weightedRowCoefficient,hx₁] using hpos
  by_cases hx₂ : (x.side hx .y).rowCoefficient C j J = 0
  · simpa [SmoothedWord.weightedRowCoefficient,hx₂] using hpos
  obtain ⟨hk,hd⟩ := kernelSides_degreecount x.1.term x.2 x.1.2.2 hx.1 hx.2 hsyntax C i j I J
    (kernelSide_valid _ _ _ hreg .x) (kernelSide_valid _ _ _ hreg .y) hx₁ hx₂
  have hv := kernelSide_endV x.1.term x.2 x.1.2.2 hx.1 hx.2
  exact pair_scale C (x.side hx .x) (x.side hx .y) i j I J (zero_le_one.trans hH)
    (totalLength_nonneg _) hκ ha hn hζ (hv .x) (hv .y) (hlog x hx hu i j hi hj)
    (by unfold SmoothedWord.coefficientDegree; rw [← add_assoc]; exact hk)
    (by unfold SmoothedWord.coefficientDegree; rw [← add_assoc]; exact Nat.le.intro hd)
    (hh .x i I) (hh .y j J)


theorem score_pairEntryEstimate {G A : Type*} [Group G] [DecidableEq G] [Fintype A]
    [Countable G] (P : Group.Generators G A) (cG : ℝ) {L η : ℝ} (hL : 1 ≤ L) (hn : 1 ≤ (n:ℝ))
    (hη0 : 0 < η) (hη1 : η ≤ 1/1000) (J : ℕ) (hJ : 0 < J)
    (hJmin : dyadicRadius L n J ≤ 1/32) (hJmax : 1/32 < dyadicRadius L n (J+1))
    (τ : Icc (0:ℝ) 1) (b : Option Side) (hT : 0 ≤ T)
    (hr : scorePositionRadius/5*n ≤ scoreTransportConstant scorePositionRoot T *
      (n:ℝ)^(9/8:ℝ)*(radius n/2)^2)
    (hk : 2/L ≤ κ/2) (he : 40*T*η ≤ γ/8)
    (hτ : b ≠ none → (τ:ℝ) = 1)
    (hH : 1 ≤ H) (hκ : 0 ≤ κ) (ha : 4*κ ≤ a) (hζ : 1 ≤ ζ*n)
    (hl : KernelSyntax D T c l) (hq : ∀ m, ∀ q ∈ l m, NormalWord q.word) :
    letI := P.normedGroup
    let hn' := zero_lt_one.trans_le hn
    let p := CurvatureParameters.ofScore P cG L n hL hn' η hη0 hη1 J hJmin
    let field := scorePositionField P L n hL hn' J hJ hJmin hJmax
    SideCoefficientBounds (p.connection τ) κ γ H T ζ n c →
    PairEntryEstimate (p.connection τ) (RowIndex.weight κ ζ n (pathVariation dist))
      field (radius n) b a (pairConstant H c) T ζ n (γ/4*n - kernelLoss b (scorePositionRadius/5) n) l := by
  let := P.normedGroup
  intro hn' p field hside
  exact pairEntryEstimate_of_side hH hκ ha hn hζ hl hq hside fun x hx hu i j =>
    kernel_transport_log P cG hL hn' hη0 hη1 J hJ hJmin hJmax x hx hu i j τ b hT hr hk he hτ

end Novikov.PathCalculus
