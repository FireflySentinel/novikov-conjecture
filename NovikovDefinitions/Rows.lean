module

public import NovikovDefinitions.TestForms

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

abbrev JumpLabels (G : Type*) (n : ℕ) :=
  {l : Fin (n+1) → G // ∀ i : Fin n, l i.castSucc ≠ l i.succ}

abbrev OpenCuts (n : ℕ) := {v : Fin n → ℝ // Chart.Interior v}

abbrev RowLabel (G : Type*) := Σ n : ℕ, JumpLabels G n × Finset (Fin n)

abbrev RowIndex (G : Type*) := Σ k : RowLabel G, OpenCuts k.1

variable {G : Type*} {n : ℕ}

def labelChart (l : JumpLabels G n) (v : OpenCuts n) : Chart G n :=
  ⟨l.val,v.val,v.property.1.monotone,fun i => (v.property.2 i).2.le⟩

def axisIndex (n : ℕ) : Fin n ↪ ℤ :=
  ⟨fun i => i.val,fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)⟩

namespace RowIndex

def chart (i : RowIndex G) := labelChart i.1.2.1 i.2

def path (i : RowIndex G) := i.chart.path

def monomial (i : RowIndex G) : Finset ℤ := i.1.2.2.map (axisIndex i.1.1)

def degree (i : RowIndex G) : ZMod 2 := i.monomial.card

def weight (κ ζ : ℝ) (n : ℕ) (V : Path G → ℝ) (i : RowIndex G) : ℝ :=
  Real.exp (κ * V i.path) * (ζ * n) ^ i.monomial.card

def eval (i : RowIndex G) (F : ChartFamily G) : ℝ :=
  F i.1.1 i.chart.labels (cutCoordinates i.chart.cuts) i.monomial

end RowIndex

end Novikov.PathCalculus
