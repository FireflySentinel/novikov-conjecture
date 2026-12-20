module

public import NovikovDefinitions.ReducedCharts
public import NovikovDefinitions.Transport
public import NovikovDefinitions.WordEvaluation
public import NovikovDefinitions.BlockNorm
public import NovikovDefinitions.NormalWord
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section

open Bost Bost.CrossedProduct WithLp MeasureTheory MeasureTheory.VectorMeasure Set Filter Function
open Novikov.Cut Novikov.PathCalculus Novikov.IntegratedWords
open scoped Matrix Matrix.Norms.Operator ENNReal Classical NNReal ContDiff Topology

namespace Novikov.Cut

variable {G A d : Type*} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [Fintype d] [DecidableEq d]

def pointWeight (a : Matrix d d (CutAlgebra α)) (g : G) : ℝ :=
  cNorm (coeffBlock a g) + if g = 1 then cNorm (scalarBlock a) else 0

def radius (n : ℕ) := (n : ℝ) ^ (-(1 / 32 : ℝ))

end Novikov.Cut

namespace Novikov.Moment

variable {G A ι : Type*} [Group G] [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [CompleteSpace A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  {α : IsometricAction ℂ G A} [Fintype ι] [DecidableEq ι]

local notation "B" => CutAlgebra α
local notation "M" => Matrix ι ι B

def coefficient (i j : ι) (g : G) (a : M) : A := (ofLp (a i j)).snd g

def coefficientTerm (a : M) (g : G) : M :=
  Matrix.of (fun i j => toLp 1 (⟨if g=1 then (ofLp (a i j)).fst else 0,
    CrossedProduct.single (α := α) g (coefficient i j g a)⟩ :
    Unitization ℂ (CrossedProduct α)))

end Novikov.Moment

namespace Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
  {d : Type} [Fintype d] [DecidableEq d]

def wordBlock (p : Matrix d d (CutAlgebra α)) (l : List G) :=
  (l.map (Moment.coefficientTerm p)).prod

end Novikov.Cut

namespace Novikov.Sampling

variable {X J : Type*} [MeasurableSpace X] [Fintype J]

def atomicRow (z : J → X) (c : J → ℝ) : VectorMeasure X ℝ :=
  ∑ j, VectorMeasure.dirac (z j) (c j)

end Novikov.Sampling

namespace Novikov.PathCalculus

section

variable {G : Type*} {k n N : ℕ}

def closedCuts (k : ℕ) : Set (Fin k → ℝ) :=
  Icc (-1) 0 ∩ {v | Monotone v}

def closedChart (b : Fin (k+1) → G) (v : closedCuts k) : Chart G k :=
  ⟨b,v.val,v.property.2,v.property.1.2⟩

def PathContinuous {Y : Type*} [TopologicalSpace Y] (f : Path G → Y) : Prop :=
  ∀ k (b : Fin (k+1) → G), Continuous (fun v : closedCuts k => f (closedChart b v).path)

abbrev Positions (G : Type*) := lp (fun _ : G => ℝ) 2

structure PositionField (G : Type*) [Group G] (N : ℕ) where
  q : Path G → ℝ
  π : Path G → Positions G
  q_range : ∀ x, q x ∈ Icc 0 1
  invariant : ∀ x g, q (x.translate g) = q x
  equivariant : ∀ x g h, π (x.translate g) h = π x (g⁻¹*h)
  continuous_q : PathContinuous q
  continuous_π : PathContinuous π
  nonneg : ∀ x, 0.70 < q x → ∀ g, 0 ≤ π x g
  finite : ∀ x, 0.70 < q x → (support fun g => π x g).Finite
  card : ∀ x, 0.70 < q x → (support fun g => π x g).ncard ≤ N
  mass : ∀ x, 0.70 < q x → ∑ᶠ g, π x g = 1

end

section

variable {G : Type*} [Group G] {N n : ℕ}

namespace PositionField

variable (s : PositionField G N)

def bad (r : ℝ) (x y : Path G) :=
  min (s.q x) (s.q y) ≤ 0.72 ∨ r / 2 < dist (s.π x) (s.π y)

end PositionField

def labelsVariation (dist : G → G → ℝ) {n : ℕ} (labels : Fin (n+1) → G) : ℝ :=
    (∑ i : Fin n, dist (labels i.castSucc) (labels i.succ)) + dist (labels (Fin.last n)) 1

def pathVariation (dist : G → G → ℝ) (p : Path G) : ℝ :=
  labelsVariation dist (Chart.canonical p).labels

end

section

variable {G : Type*} [Group G]

namespace RowIndex

def full (i : RowIndex G) : FullChart G := ⟨i.1.1,i.chart⟩

end RowIndex

namespace FullChart

def axisAt (c : FullChart G) (t : ℝ) : ℤ :=
  sInf {j : ℤ | ∃ i, c.2.cuts i = t ∧ j = (i.val:ℤ)}

def liftedBasis (c : FullChart G) (p : Path G) (J : Finset (Fin p.jumps.card)) : Gr ℝ :=
  ⟨fun I => if I = J.image (fun j => c.axisAt ((Chart.canonical p).cuts j)) then 1 else 0⟩

end FullChart

def constantForm (f : Gr ℝ) : ChartFamily G := fun _ _ _ => f

def applySingle (C : ChartConnection G) : SingleLetter G → ChartFamily G → ChartFamily G
  | .translate g => fun f n b => f n (fun i=>g⁻¹*b i)
  | .interval .H u => C.H u
  | .interval .Y u => C.Y u
  | .interval .K u => C.K u
  | .interval .L u => C.L u
  | .curvature => C.O

def applySingleWord (C : ChartConnection G) (l : List (SingleLetter G)) (f : ChartFamily G) : ChartFamily G := l.foldr (applySingle C) f

end

section

variable {G : Type*} [Group G]

def standardChart (G : Type*) [Group G] : FullChart G :=
  ⟨0,fun _ => 1, Fin.elim0, fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

structure SmoothedWord (G : Type*) where
  letters : List (SingleLetter G)
  outer : ℕ
  parity : Bool
  time : 2 ≤ elapsed letters

namespace SmoothedWord

variable (w : SmoothedWord G)

def path : Path G := ((standardChart G).terminal w.letters).2.path

abbrev Monomial := Finset (Fin w.path.jumps.card)

def output (J : w.Monomial) : RowIndex G := .ofPath w.path J

def sign (i : RowIndex G) : ℝ :=
  if w.parity then (-1 : ℝ) ^ i.monomial.card else 1

def operator (C : ChartConnection G) (f : ChartFamily G) : ChartFamily G :=
  parityOperator^[w.parity.toNat] (C.D^[w.outer] (applySingleWord C w.letters f))

def basisInput (i : RowIndex G) (J : w.Monomial) : ChartFamily G :=
  constantForm ((i.full.terminal w.letters).liftedBasis w.path J)

def outputColumn (C : ChartConnection G) (i : RowIndex G) (J : w.Monomial) : ChartFamily G :=
  applySingleWord C w.letters (w.basisInput i J)

def rowCoefficient (C : ChartConnection G) (i : RowIndex G) (J : w.Monomial) : ℝ :=
  w.sign i * i.eval (C.D^[w.outer] (w.outputColumn C i J))

def rows (C : ChartConnection G) (i : RowIndex G) : VectorMeasure (RowIndex G) ℝ :=
  Sampling.atomicRow w.output (w.rowCoefficient C i)

def weightedRowCoefficient (C : ChartConnection G) (weight : RowIndex G → ℝ) (i : RowIndex G) (J : w.Monomial) : ℝ :=
  w.rowCoefficient C i J * weight (w.output J) / weight i

def weightedRows (C : ChartConnection G) (weight : RowIndex G → ℝ) (i : RowIndex G) : VectorMeasure (RowIndex G) ℝ :=
  Sampling.atomicRow w.output (w.weightedRowCoefficient C weight i)

variable (C : ChartConnection G) (weight : RowIndex G → ℝ)

def rowNorm (P : RowIndex G → Prop) : ℝ≥0∞ :=
  ⨆ i, ⨆ (_ : P i), (w.weightedRows C weight i).variation univ

end SmoothedWord


end

section

variable {G : Type*} [Group G]

inductive ScalarStep (G : Type*) where
  | pass
  | grade
  | diff
  | single (a : SingleLetter G)

namespace ScalarStep

def odd : ScalarStep G → Bool
  | .diff => true
  | .single (.interval .H _) => true
  | .single (.interval .L _) => true
  | _ => false

def letters : List (ScalarStep G) → List (SingleLetter G)
  | [] => []
  | .single a::l => a::letters l
  | _::l => letters l

def outer : List (ScalarStep G) → ℕ
  | [] => 0
  | .diff::l => outer l + 1
  | _::l => outer l

def parity : List (ScalarStep G) → Bool
  | [] => false
  | .grade :: l => !(parity l)
  | _ :: l => parity l

def phase : List (ScalarStep G) → Bool
  | [] => false
  | a::l => (phase l) ^^ (parity l && a.odd)

def smoothed (l : List (ScalarStep G)) (ht : 2 ≤ elapsed (letters l)) : SmoothedWord G :=
  ⟨letters l,outer l,parity l,ht⟩

end ScalarStep

def TimedOperator.onSide (s : Side) (a : TimedOperator) : ScalarStep G :=
  if a.side = s then
    match a with
    | .differential _ => .diff
    | .curvature _ => .single .curvature
    | .interval k _ u => .single (.interval k u)
  else if s = .x ∧ a.odd then .grade else .pass

def ExpandedOperator.stepFor (s : Side) : ExpandedOperator G → ScalarStep G
  | .translation g => .single (.translate (if s = .x then g else g⁻¹))
  | .letter a => a.onSide s

def ExpandedOperator.timed : ExpandedOperator G → Option TimedOperator
  | .translation _ => none
  | .letter a => some a

def program (s : Side) (w : List (ExpandedOperator G)) : List (ScalarStep G) :=
  (if s = .x then w else w.reverse).map (ExpandedOperator.stepFor s)

end

section

open ScalarStep IntegratedWords

variable {G : Type*} [Group G] {m : ℕ} (q : IntegratedWord m) (u : Times m) (g : Fin (m+1) → G)

def expandedSide (s : Side) : List (ScalarStep G) :=
  program s (expandWord (timeAssignment q.word u) g)

def wordSign (s : Side) : ℝ := if phase (expandedSide q u g s) then -1 else 1

def kernelSide (hu : u ∈ orthant m) (ht : ∀ s, 2 ≤ IntegratedWords.sideTime q s u)
    (s : Side) : SmoothedWord G := by
  have elapsed_map_step (s : Side) (w : List (ExpandedOperator G)) :
      elapsed (letters (w.map (ExpandedOperator.stepFor s))) =
        wordTime (w.filterMap ExpandedOperator.timed) s := by
    induction w with
    | nil => simp [elapsed,letters,wordTime]
    | cons a w ih =>
      rw [List.map_cons,List.filterMap_cons]
      cases a with
      | translation g =>
        simpa [letters,ExpandedOperator.stepFor,ExpandedOperator.timed,elapsed,
          SingleLetter.duration] using ih
      | letter a =>
        unfold elapsed wordTime at ih
        cases a with
        | interval k t u =>
          cases s <;> cases t <;> cases k <;>
            simp [ExpandedOperator.stepFor,ExpandedOperator.timed,TimedOperator.onSide,
              TimedOperator.time,TimedOperator.side,TimedOperator.odd,letters,elapsed,
              SingleLetter.duration,wordTime,ih]
        | differential t | curvature t =>
          cases s <;> cases t <;>
            simp [ExpandedOperator.stepFor,ExpandedOperator.timed,TimedOperator.onSide,
              TimedOperator.time,TimedOperator.side,TimedOperator.odd,letters,elapsed,
              SingleLetter.duration,wordTime,ih]
  have elapsed_program (s : Side) (w : List (ExpandedOperator G)) :
      elapsed (letters (program s w)) = wordTime (w.filterMap ExpandedOperator.timed) s := by
    rw [program,elapsed_map_step]
    split
    · rfl
    · simp [wordTime]
  have expandWordAux_timed (g : ℕ → G) (w : TimedWord) (i : ℕ) :
      (expandWordAux g w i).filterMap ExpandedOperator.timed = w := by
    induction w generalizing i with
    | nil => rfl
    | cons a w ih =>
      cases a <;> simp [expandWordAux,List.filterMap_cons,ExpandedOperator.timed,ih]
  have expandWord_timed {m : ℕ} (w : TimedWord) (g : Fin (m+1) → G) :
      (expandWord w g).filterMap ExpandedOperator.timed = w := by
    simp [expandWord,List.filterMap_cons,ExpandedOperator.timed,expandWordAux_timed]
  let intervalTime (u : ℕ → ℝ≥0) (s : Side) (l : List Side) (b : ℕ) : ℝ :=
    ∑ i : Fin l.length, if l[i.val] = s then (u (b+i.val) : ℝ) else 0
  have intervalTime_cons (u : ℕ → ℝ≥0) (s t : Side) (l : List Side) (b : ℕ) :
      intervalTime u s (t::l) b = (if s = t then (u b : ℝ) else 0) + intervalTime u s l (b+1) := by
    unfold intervalTime
    erw [Fin.sum_univ_succ (n:=l.length)]
    simp [eq_comm (a:=s),Nat.add_assoc,Nat.add_comm 1]
  have wordTime_assignment (u : ℕ → ℝ≥0) (s : Side) (w : OperatorWord) (b : ℕ) :
      (wordTime (timeAssignmentAux u w b) s : ℝ) = intervalTime u s (intervalSides w) b := by
    induction w generalizing b with
    | nil =>
      have h : intervalTime u s [] b = 0 := by
        unfold intervalTime
        let : IsEmpty (Fin ([] : List Side).length) := ⟨fun i => Fin.elim0 i⟩
        exact Finset.sum_of_isEmpty _
      simpa [timeAssignmentAux,wordTime,intervalSides] using h.symm
    | cons a w ih =>
      rcases a with ⟨k,t⟩
      unfold wordTime at *
      simp only [TimedOperator.time] at ih
      cases k <;> simp [timeAssignmentAux,TimedOperator.time,OperatorKind.intervalCount,
          intervalSides,intervalTime_cons,ih,apply_ite (fun t : ℝ≥0 => (t:ℝ))]
  have intervalSides_length (w : OperatorWord) : (intervalSides w).length = wordIntervals w := by
    induction w with
    | nil => rfl
    | cons q w ih =>
      rcases q with ⟨k,s⟩
      cases k <;> simp [intervalSides,wordIntervals,OperatorKind.intervalCount,ih] <;> omega
  have wordTime_sideTime {m : ℕ} (q : IntegratedWord m) (u : Times m) (hu : u ∈ orthant m) (s : Side) :
      (wordTime (timeAssignment q.word u) s : ℝ) = IntegratedWords.sideTime q s u := by
    rw [timeAssignment,wordTime_assignment,IntegratedWords.sideTime]
    unfold intervalTime
    have he := (intervalSides_length q.word).trans q.length_eq
    refine Fintype.sum_equiv (finCongr he) _ _ ?_
    intro i
    have hi : i.val < m := i.isLt.trans_eq he
    simp [IntegratedWord.intervalSide,hi,Real.coe_toNNReal _ (hu _),Fin.cast]
  have elapsed_expand {m : ℕ} (q : IntegratedWord m) (u : Times m) (hu : u ∈ orthant m)
      (g : Fin (m+1) → G) (s : Side) :
      elapsed (letters (program s (expandWord (timeAssignment q.word u) g))) =
      IntegratedWords.sideTime q s u := by
    rw [elapsed_program,expandWord_timed,wordTime_sideTime q u hu]
  exact smoothed (expandedSide q u g s) (by
    rw [expandedSide,elapsed_expand q u hu g s]
    exact ht s)

end

section

variable (G : Type*) (l : RawSeries)

abbrev WordIndex := Σ m, Fin (l m).length × (Fin (m+1) → G)

abbrev WordPoint := Σ i : WordIndex G l, Times i.1

def wordMeasure : Measure (WordPoint G l) :=
  Measure.sum fun i : WordIndex G l =>
    (volume.restrict (orthant i.1)).map (Sigma.mk (β:=fun j : WordIndex G l => Times j.1) i)

variable {G l}

def WordIndex.term (i : WordIndex G l) := (l i.1).get i.2.1

end

section

variable {G : Type*} [Group G] {N : ℕ} {l : RawSeries} (x : WordPoint G l)

def WordPoint.active : Prop :=
  x.2 ∈ orthant x.1.1 ∧ ∀ t, 2 ≤ IntegratedWords.sideTime x.1.term t x.2

def WordPoint.side (hx : x.active) (t : Side) : SmoothedWord G :=
  kernelSide x.1.term x.2 x.1.2.2 hx.1 hx.2 t

def WordPoint.increments := List.ofFn x.1.2.2

def WordPoint.scalar :=
  x.1.term.multiplier x.2 * wordSign x.1.term x.2 x.1.2.2 .x * wordSign x.1.term x.2 x.1.2.2 .y

end

section

variable {G : Type*} [Group G] {N : ℕ} (s : PositionField G N) (r : ℝ) (w z : SmoothedWord G) (h : G)

def PositionField.leftBad (i : RowIndex G) :=
  s.bad r i.path (w.path.translate h)

def PositionField.rightBad (i : RowIndex G) :=
  s.bad r (i.path.translate h) z.path

variable {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d]
    (C : ChartConnection G) (weight : RowIndex G → ℝ) (p : Matrix d d (CutAlgebra α)) (l : List G) (a : ℝ)

def rowProduct (P Q : RowIndex G → Prop) : ℝ≥0∞ :=
  ‖a‖ₑ * w.rowNorm C weight P * z.rowNorm C weight Q * ENNReal.ofReal (blockNorm (wordBlock p l))

end

section

variable {G : Type*} [Group G] {N : ℕ} {l : RawSeries} (x : WordPoint G l)
    {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] (C : ChartConnection G) (weight : RowIndex G → ℝ)
    (p : Matrix d d (CutAlgebra α)) (s : PositionField G N) (r : ℝ) (b : Option Side)

def absoluteTerm : ℝ≥0∞ :=
  if h : x.active then
    rowProduct (x.side h .x) (x.side h .y) C weight p x.increments (x.1.term.multiplier x.2)
      (if b = some .x then s.leftBad r (x.side h .x) x.increments.prod else fun _ => True)
      (if b = some .y then s.rightBad r (x.side h .y) x.increments.prod else fun _ => True)
  else 0

def absoluteSum (l : RawSeries) : ℝ≥0∞ :=
  ∫⁻ x, absoluteTerm x C weight p s r b ∂wordMeasure G l

end

section

variable {G : Type*} [SeminormedGroup G] {l : RawSeries} {m : ℕ}

def totalLength (g : Fin (m+1) → G) : ℝ := ∑ i, ‖g i‖

def largeWords (k : ℕ) (f : WordPoint G l → ℝ≥0∞) (x : WordPoint G l) :=
  if k < x.1.1 ∨ (k:ℝ) < totalLength x.1.2.2 then f x else 0

def tailMass (l : RawSeries) (f : WordPoint G l → ℝ≥0∞) (k : ℕ) :=
  ∫⁻ x, largeWords k f x ∂wordMeasure G l

end

section

variable {G : Type*} [SeminormedGroup G]
    {A : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
    {d : Type} [Fintype d] [DecidableEq d] {N : ℕ}

def AbsoluteBounds (p : Matrix d d (CutAlgebra α)) (C : ChartConnection G)
    (weight : RowIndex G → ℝ) (s : PositionField G N) (r γ c : ℝ) (n : ℕ)
    (l : RawSeries) : Prop :=
  absoluteSum C weight p s r none l ≤ ENNReal.ofReal (Real.exp (γ*n)) ∧
    tailMass l (fun x => absoluteTerm x C weight p s r none) (n^2) ≤
      ENNReal.ofReal (Real.exp (-(c*(n:ℝ)^2)))


end


end Novikov.PathCalculus
