module

public import NovikovDefinitions.Charts
public import NovikovDefinitions.GrCalculus

@[expose] public section

noncomputable section

open scoped ContDiff

namespace Novikov.PathCalculus

variable {G : Type*} [Group G]

def cutCoordinates {n : ℕ} (v : Fin n → ℝ) : ℤ → ℝ :=
  fun i => if h : 0 ≤ i ∧ i.toNat < n then v ⟨i.toNat,h.2⟩ else 0

def validCutCoordinates {n : ℕ} (v : Fin n → ℝ) : Prop := Monotone v ∧ ∀ i, v i ≤ 0

def cutsToChart {n : ℕ} (labels : Fin (n+1) → G) (v : Fin n → ℝ) (h : validCutCoordinates v) : Chart G n :=
  ⟨labels,v,h.1,h.2⟩

def evaluateDifferentialForm {n k : ℕ} (f : Gr ℝ) (vectors : Fin k → (Fin n → ℝ)) : ℝ :=
  ∑ I ∈ (chartAxes n).powerset, if h : I.card = k then
    f I * Matrix.det (fun i j : Fin k => cutCoordinates (vectors j) (I.orderEmbOfFin h i)) else 0

structure ChartPlot (G : Type*) (r : ℕ) where
  cuts : ℕ
  labels : Fin (cuts+1) → G
  cutMap : (Fin r → ℝ) → (Fin cuts → ℝ)
  smooth : ContDiff ℝ ∞ cutMap

namespace ChartPlot

variable {r : ℕ}

def validAt (p : ChartPlot G r) (z : Fin r → ℝ) : Prop := validCutCoordinates (p.cutMap z)

def valueAt (p : ChartPlot G r) (z : Fin r → ℝ) (h : p.validAt z) : Path G :=
  (cutsToChart p.labels (p.cutMap z) h).path

def pullbackValue {k : ℕ} (p : ChartPlot G r) (f : ChartFamily G) (z : Fin r → ℝ)
    (vectors : Fin k → (Fin r → ℝ)) : ℝ :=
  evaluateDifferentialForm (f p.cuts p.labels (cutCoordinates (p.cutMap z)))
    (fun i => fderiv ℝ p.cutMap z (vectors i))

end ChartPlot

def chartCompatibleOn (a b : ℝ) (f : ChartFamily G) : Prop :=
  ∀ (r : ℕ) (p q : ChartPlot G r) (U : Set (Fin r → ℝ)), IsOpen U →
    (∀ z ∈ U, p.validAt z ∧ q.validAt z) →
    (∀ z (_hz : z ∈ U) (hp : p.validAt z) (hq : q.validAt z) (t : UnitTime),
      a ≤ (t : ℝ) → (t : ℝ) < b → (p.valueAt z hp).value t = (q.valueAt z hq).value t) →
    ∀ z ∈ U, ∀ (k : ℕ) (vectors : Fin k → (Fin r → ℝ)),
      p.pullbackValue f z vectors = q.pullbackValue f z vectors

def formCoordinateDerivs : List ℤ → ((ℤ → ℝ) → ℝ) → (ℤ → ℝ) → ℝ
  | [], f => f
  | i::l, f => Gr.pd i (formCoordinateDerivs l f)

def chartFiniteAxes (f : ChartFamily G) : Prop :=
  ∀ n labels v I, ¬ I ⊆ chartAxes n → f n labels v I = 0

def chartFiniteDependence (f : ChartFamily G) : Prop :=
  ∀ n labels v w, (∀ i ∈ chartAxes n, v i = w i) → f n labels v = f n labels w

def chartDegreeBound (f : ChartFamily G) (d : ℕ) : Prop :=
  ∀ n labels v I, d < I.card → f n labels v I = 0

def chartCoefficientBound (f : ChartFamily G) : Prop :=
  ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ n labels (v : Fin n → ℝ), validCutCoordinates v →
    ∀ I (l : List ℤ), l.length = j →
      |formCoordinateDerivs l (fun w => f n labels w I) (cutCoordinates v)| ≤ C ^ (n+1)

structure TestForm (G : Type*) [Group G] where
  charts : ChartFamily G
  smooth : chartSmooth charts
  finiteAxes : chartFiniteAxes charts
  finiteDependence : chartFiniteDependence charts
  degree : ∃ d, chartDegreeBound charts d
  compatible : chartCompatibleOn (-1) 0 charts
  leftLocal : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ chartCompatibleOn (-1+ε) 0 charts
  coordinateBound : chartCoefficientBound charts

end Novikov.PathCalculus
