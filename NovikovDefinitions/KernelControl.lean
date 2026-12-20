module

public import NovikovDefinitions.KernelEstimates
public import NovikovDefinitions.Curvature

@[expose] public section

noncomputable section

open Bost Novikov.Cut Novikov.IntegratedWords MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Matrix.Norms.Operator

namespace Novikov

def kernelLengthTerm (K ζ n : ℝ) (m : ℕ) : ℝ :=
  (K * ζ) ^ m * (n : ℝ) ^ m / m.factorial * (1 + m / n) ^ ((m : ℝ) / 4)

namespace IntegratedWords

def timeSimplex (n : ℕ) (T : ℝ) : Set (Times n) :=
  orthant n ∩ {u | totalTime u ≤ T}

end IntegratedWords

namespace PathCalculus

section Length

variable {G : Type*} [SeminormedGroup G] {m : ℕ} {l : RawSeries}

def RegularTimes (u : Times m) : Prop :=
  (∀ i, 0 < u i) ∧ ∀ l : List (Fin m), (l.map u).sum ≠ 1

def lengthFactor (ζ n : ℝ) (m : ℕ) := (ζ*n)^m * (1 + m/n)^((m:ℝ)/4)

def massAtLength (l : RawSeries) (f : WordPoint G l → ℝ≥0∞) (m : ℕ) : ℝ≥0∞ :=
  ∑ j : Fin (l m).length, ∑' g : Fin (m+1) → G,
    ∫⁻ u in orthant m, f ⟨⟨m,j,g⟩,u⟩

def wordMoment (a : ℝ) (f : WordPoint G l → ℝ≥0∞) (x : WordPoint G l) :=
  ENNReal.ofReal (Real.exp (a * totalLength x.1.2.2)) * f x

variable {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] (p : Matrix d d (CutAlgebra α))

def weightedBlock (κ : ℝ) (g : Fin (m+1) → G) : ℝ :=
  Real.exp (κ * totalLength g) * blockNorm (wordBlock p (List.ofFn g))

end Length

def lengthBound (K ζ n t : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp t * kernelLengthTerm K ζ n m)

def LengthEstimates (a K ζ γ c₀ c : ℝ) (n : ℕ) : Prop :=
  let B := lengthBound K ζ n (γ/2*n)
  (∑' m, B m) ≤ ENNReal.ofReal (Real.exp (γ*n)) ∧
    (∑' m, if n^2 < m then B m else 0) +
      ENNReal.ofReal (Real.exp (-a*↑(n^2))) * ∑' m, B m ≤
        ENNReal.ofReal (Real.exp (-(c*(n:ℝ)^2))) ∧
    (∑' m, lengthBound K ζ n (γ/2*n-c₀*n) m) ≤
      ENNReal.ofReal (Real.exp (-100*(γ*n)))

section PairBounds

variable {G : Type*} [Group G] [Countable G]
    (C : ChartConnection G) (weight : RowIndex G → ℝ)
    {N : ℕ} (s : PositionField G N) (r : ℝ) (b : Option Side)
    {l : RawSeries} (x : WordPoint G l)

def PairEntryBound (B : ℝ) : Prop :=
  ∀ hx : x.active, ∀ i j,
    (b = some .x → s.leftBad r (x.side hx .x) x.increments.prod i) →
    (b = some .y → s.rightBad r (x.side hx .y) x.increments.prod j) →
    ∀ I J, |(x.side hx .x).weightedRowCoefficient C weight i I| *
      |(x.side hx .y).weightedRowCoefficient C weight j J| ≤ B

end PairBounds

section Majorants

variable {G : Type*} [SeminormedGroup G]
    {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] (p : Matrix d d (CutAlgebra α))
    {l : RawSeries}

def wordMajorant (a K T ζ : ℝ) (n : ℕ) (t : ℝ) (x : WordPoint G l) : ℝ :=
  if x.2 ∈ timeSimplex x.1.1 T then
    K^(x.1.1+1) * Real.exp t * lengthFactor ζ n x.1.1 * weightedBlock p a x.1.2.2
  else 0

structure KernelSyntax (D T : ℝ) (c : ℕ) (l : RawSeries) : Prop where
  count : ∀ m, ((l m).length : ℝ) ≤ D^(m+1)
  words : ∀ m q, q ∈ l m → SyntaxBound c q.word
  support : ∀ m q, q ∈ l m → ∀ u ∈ orthant m, T < totalTime u → q.multiplier u = 0
  size : ∀ m q, q ∈ l m → ∀ u ∈ orthant m, |q.multiplier u| ≤ D^(m+1)

def pairMajorant (a H ζ : ℝ) (n : ℕ) (t : ℝ) (x : WordPoint G l) :=
  H^(x.1.1+1) * Real.exp t * lengthFactor ζ n x.1.1 * Real.exp (a * totalLength x.1.2.2)

def EnvelopeAt (a D H T ζ γ c₀ c : ℝ) (n : ℕ) : Prop :=
  ∃ K : ℝ, LengthEstimates a K ζ γ c₀ c n ∧
    ∀ l : RawSeries, (∀ m, ((l m).length : ℝ) ≤ D^(m+1)) → ∀ loss : ℝ, ∀ m,
      massAtLength l (wordMoment a fun x => ENNReal.ofReal
        (wordMajorant p a (4*D*H) T ζ n (γ/4*n-loss) x)) m ≤
        lengthBound K ζ n (γ/2*n-loss) m

variable [Countable G] {N : ℕ}

def PairEntryEstimate (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (s : PositionField G N) (r : ℝ) (b : Option Side) (a H T ζ : ℝ) (n : ℕ)
    (t : ℝ) (l : RawSeries) : Prop :=
  ∀ x : WordPoint G l, RegularTimes x.2 → x.2 ∈ timeSimplex x.1.1 T →
    PairEntryBound C weight s r b x (pairMajorant a H ζ n t x)

end Majorants

def kernelLoss (b : Option Side) (c₀ : ℝ) (n : ℕ) :=
  if b = none then 0 else c₀*n

structure KernelRows (G : Type*) [SeminormedGroup G] [DecidableEq G] [Countable G]
    (a κ H T ζ γ : ℝ) (s N n : ℕ) where
  parameters : CurvatureParameters G
  regular : RegularPathConnection G
  connectionCoeff : ∀ τ : Icc (0:ℝ) 1, (regular.connection τ).coeff = parameters.coeff τ
  position : PositionField G N
  dimension : 0 < N
  estimate : ∀ (τ : Icc (0:ℝ) 1) (b : Option Side), (b ≠ none → (τ:ℝ) = 1) →
    ∀ {D : ℝ} {l : RawSeries}, KernelSyntax D T s l → (∀ m, ∀ q ∈ l m, NormalWord q.word) →
      PairEntryEstimate (regular.connection τ) (RowIndex.weight κ ζ n (pathVariation dist))
        position (radius n) b a H T ζ n (γ/4*n-kernelLoss b (scorePositionRadius/5) n) l

section Control

variable {G A : Type*} [SeminormedGroup G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]
    (p : Matrix d d (CutAlgebra α))
    [DecidableEq G] [Countable G]

structure KernelControl (κ₀ D H T ζ γ c : ℝ) (s N n : ℕ) where
  rows : KernelRows G (κ₀/2) (κ₀/12) H T ζ γ s N n
  envelope : EnvelopeAt p (κ₀/2) D H T ζ γ (scorePositionRadius/5) c n
  moment : 0 < κ₀
  coefficient : 1 ≤ D
  growth : 1 ≤ H
  scaling : 0 < ζ
  degree : 1 ≤ ζ*n

end Control

end PathCalculus

end Novikov
