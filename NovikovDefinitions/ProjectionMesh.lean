module

public import NovikovDefinitions.ProjectionWords

public import NovikovDefinitions.KernelControl
public import NovikovDefinitions.RowPartition
public import NovikovDefinitions.ProjectionWeightedProduct
public import NovikovDefinitions.HermitianTransfer
public import NovikovDefinitions.Projection

@[expose] public section

noncomputable section

open Bost Novikov.Cut Novikov.IntegratedWords Novikov.PathCalculus MeasureTheory Set Filter Function
open scoped ENNReal Topology Classical Matrix.Norms.Operator

namespace Novikov

namespace Sampling

section Cells

variable {ι X D : Type*} [Fintype ι] [MeasurableSpace X]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

def cellSample (C : ι → Set X) (x : ι → X) (K : X → VectorMeasure X D) : Matrix ι ι D :=
  Matrix.of fun i j => K (x i) (C j)

end Cells

section Tensor

variable {ι B : Type*} [Fintype ι] [NormedAddCommGroup B] [NormedSpace ℝ B]

def pairedTensor (L R : Matrix ι ι ℝ) (a : B) : Matrix (ι × ι) (ι × ι) B :=
  Matrix.of fun x y => (L x.1 y.1 * R y.2 x.2) • a

end Tensor

end Sampling

namespace Cut

section Position

variable {G X : Type*} [Group G] {m : ℕ}

def pointMass (g : G) : EFin G := by
  let f (h : G) : ℝ := if h = g then 1 else 0
  have hf : f.support ⊆ ({g} : Set G) := by
    intro h hh
    by_contra hn
    exact hh (by simp [f, show h ≠ g from hn])
  refine ⟨f, fun h => ?_, (Set.finite_singleton g).subset hf, ?_⟩
  · by_cases h' : h = g <;> simp [f, h']
  · have h : f.support ⊆ (({g} : Finset G) : Set G) := by simpa using hf
    rw [finsum_eq_sum_of_support_subset _ h]
    simp [f]
structure SamplePosition (X G : Type*) (m : ℕ) where
  q : X → ℝ
  π : X → G → ℝ
  nonneg : ∀ x, 0.70 < q x → ∀ g, 0 ≤ π x g
  support : ∀ x, 0.70 < q x → (π x).support.Finite
  card : ∀ x, 0.70 < q x → (π x).support.ncard ≤ m
  mass : ∀ x, 0.70 < q x → ∑ᶠ g, π x g = 1

namespace SamplePosition

variable (s : SamplePosition X G m)

def high (x : X) (h : 0.70 < s.q x) : EFin G :=
  ⟨s.π x, s.nonneg x h, s.support x h, s.mass x h⟩
def μ (x : X) : EFin G :=
  if h : 0.70 < s.q x then s.high x h else pointMass 1

end SamplePosition

end Position

section Summand

variable {G A d X : Type*} [Group G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A}

structure SampleSummand (α : IsometricAction ℂ G A) (X d : Type*) where
  g : G
  L : Matrix X X ℝ
  R : Matrix X X ℝ
  a : Matrix d d (CutAlgebra α)
  q₁ : ℝ
  q₂ : ℝ
  π₁ : EFin G
  π₂ : EFin G

namespace SampleSummand

variable (F : SampleSummand α X d) [Fintype d] [Fintype X]

def value := Sampling.pairedTensor F.L F.R F.a

end SampleSummand

variable [Fintype d] [Fintype X]

local notation "T" => TransferMatrix α X d

local instance transferMatrixNorm : NormedAddCommGroup T :=
  Matrix.linftyOpNormedAddCommGroup
local instance transferMatrixENorm : ESeminormedAddCommMonoid T :=
  SeminormedAddCommGroup.toESeminormedAddCommMonoid
local instance transferMatrixComplete : CompleteSpace T :=
  inferInstanceAs (CompleteSpace ((X × X) → (X × X) → Matrix d d (CutAlgebra α)))

end Summand

end Cut

namespace PathCalculus

section PositionSample

variable {G : Type*} [Group G] {N : ℕ}

namespace PositionField

variable (s : PositionField G N)

def sample : SamplePosition (Path G) G N where
  q := s.q
  π x g := s.π x g
  nonneg := s.nonneg
  support := s.finite
  card := s.card
  mass := s.mass

end PositionField

end PositionSample

section RowSample

variable {G : Type*} [Group G]

namespace SmoothedWord

variable (w : SmoothedWord G) {ι : Type*} [Fintype ι]

def sampledRows (C : ChartConnection G) (weight : RowIndex G → ℝ) (cells : ι → Set (RowIndex G))
    (points : ι → RowIndex G) : Matrix ι ι ℝ :=
  Sampling.cellSample cells points (w.weightedRows C weight)

end SmoothedWord

end RowSample

end PathCalculus

namespace Cut

section Words

variable {G X : Type*} [Group G] {m : ℕ}
    (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (cells : X → Set (RowIndex G)) (points : X → RowIndex G)
    {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d]
    (s : SamplePosition (Path G) G m)
    (w z : SmoothedWord G) (p : Matrix d d (CutAlgebra α)) (l : List G) (a : ℝ)

def sampledWord : SampleSummand α X d where
  g := l.prod
  L := a • w.sampledRows C weight cells points
  R := z.sampledRows C weight cells points
  a := wordBlock p l
  q₁ := s.q w.path
  q₂ := s.q z.path
  π₁ := translate l.prod (s.μ w.path)
  π₂ := s.μ z.path

end Words

end Cut

namespace PathCalculus

section KernelTerm

variable {G X : Type*} [Group G] {N : ℕ} {l : RawSeries} (x : WordPoint G l)
    {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (p : Matrix d d (CutAlgebra α)) (s : PositionField G N)
    (cells : X → Set (RowIndex G)) (points : X → RowIndex G)

def emptySummand (α : IsometricAction ℂ G A) (X d : Type*) : SampleSummand α X d where
  g := 1
  L := 0
  R := 0
  a := 0
  q₁ := 0
  q₂ := 0
  π₁ := s.sample.μ (standardChart G).2.path
  π₂ := s.sample.μ (standardChart G).2.path
def sampleTerm : SampleSummand α X d :=
  if h : x.active then
    sampledWord C weight cells points s.sample (x.side h .x) (x.side h .y)
      p x.increments x.scalar
  else emptySummand s α X d

end KernelTerm

section Sampling

variable {G X : Type*} [Group G] {N : ℕ} (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (s : PositionField G N) (cells : X → Set (RowIndex G)) (points : X → RowIndex G)
    {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] [Fintype X] (p : Matrix d d (CutAlgebra α))

attribute [local instance] Cut.transferMatrixNorm Cut.transferMatrixENorm Cut.transferMatrixComplete

def seriesSample (l : RawSeries) : TransferMatrix α X d :=
  ∫ x, (sampleTerm x C weight p s cells points).value ∂wordMeasure G l

end Sampling

def paritySign (k : ZMod 2) : ℝ := if k=0 then 1 else -1

section Parity

variable {X A : Type*} (deg : X → ZMod 2)

def pairParitySign (g : ParityIndex) (i : X × X) : ℝ :=
  paritySign (g.toAdd.1 * deg i.1 + g.toAdd.2 * deg i.2)

variable [DecidableEq X] [Ring A] [Algebra ℝ A]

def sampleParityMatrix (g : ParityIndex) : Matrix (X × X) (X × X) A :=
  Matrix.diagonal fun i => pairParitySign deg g i • (1:A)

end Parity

abbrev ProjectionTerm := WeightedSeriesTerm ProjectionPathTime
def weightedGrade (v : ProjectionPathTime) (g : ParityIndex) :
    List ProjectionTerm → RawSeries
  | [] => zeroRaw
  | b::L => if b.1 = g then sumRaw (smulRaw (b.2.1 v) b.2.2.1) (weightedGrade v g L)
    else weightedGrade v g L
def flatTime : ProjectionPathTime := ⟨0,by norm_num⟩
def curvedTime : ProjectionPathTime := ⟨2,by norm_num⟩

namespace ProjectionWeightedProduct

variable (W : ProjectionWeightedProduct)

abbrev EntryIndex := Σ i : Fin 4, Σ j : Fin 4, Fin (W.terms i j).length
abbrev ProductIndex := Σ i : Fin 4, Σ k : Fin 4, Σ j : Fin 4,
  Fin (W.terms i k).length × Fin (W.terms k j).length
def entryTerm : W.EntryIndex → ProjectionTerm
  | ⟨i,j,a⟩ => (W.terms i j)[a]
def leftIndex : W.ProductIndex → W.EntryIndex
  | ⟨i,k,_,a,_⟩ => ⟨i,k,a⟩
def productTerm : W.ProductIndex → AdmissibleSeries
  | ⟨i,k,j,a,b⟩ => W.product i k j a b
structure SyntaxBounds (D T : ℝ) (s : ℕ) : Prop where
  entry : ∀ i j (a : Fin (W.terms i j).length), KernelSyntax D T s (W.terms i j)[a].2.2.1
  product : ∀ i k j a b, KernelSyntax D T s (W.product i k j a b).1
  grade : ∀ v i j g, KernelSyntax D T s (weightedGrade v g (W.terms i j))

variable {G A : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]
    {p : Matrix d d (CutAlgebra α)} {κ₀ D H T ζ γ c : ℝ} {s N n : ℕ}
    (h : KernelControl p κ₀ D H T ζ γ c s N n)
    {δ : ℝ} (hδ : 0 < δ) [Fintype (RowSample G n hδ)]

local notation "cell" => (RowSample.cell (G:=G) (n:=n) (hδ:=hδ))
local notation "pt" => RowSample.point
local notation "s₀" => h.rows.position
local notation "wt" => RowIndex.weight (κ₀/12) ζ n (pathVariation dist)
local notation "S" => TransferMatrix α (RowSample G n hδ) d
local notation "deg" => (fun x : RowSample G n hδ => RowIndex.degree (pt x))
local notation "P" => sampleParityMatrix (A:=Matrix d d (CutAlgebra α)) deg

def sampleTermAt (a : AdmissibleSeries) (v : ProjectionPathTime) : S :=
  seriesSample (h.rows.regular.connection (projectionConnectionTime v)) wt s₀ cell pt p a.1

variable [DecidableEq (RowSample G n hδ)]

def sampledDifference (v : ProjectionPathTime) : Matrix (Fin 4) (Fin 4) S :=
  Matrix.of fun i j => ∑ l : Fin (W.terms i j).length,
    (W.terms i j)[l].2.1 v • (sampleTermAt h hδ (W.terms i j)[l].2.2 v * P (W.terms i j)[l].1)
def sampledBlocks (v : ProjectionPathTime) : Matrix (Fin 4) (Fin 4) S :=
  projectionZero + W.sampledDifference h hδ v

end ProjectionWeightedProduct

end PathCalculus

end Novikov
