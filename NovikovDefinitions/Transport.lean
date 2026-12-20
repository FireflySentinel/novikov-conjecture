module

public import NovikovDefinitions.PathOperators

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset Function
open scoped BigOperators ContDiff NNReal Classical

namespace Novikov.PathCalculus

variable {G : Type*} [Group G]

abbrev FullChart (G : Type*) := Σ n, Chart G n
namespace FullChart

def next (c : FullChart G) : SingleLetter G → FullChart G
  | .translate g => ⟨c.1,c.2.translate g⁻¹⟩
  | .interval _ u => ⟨c.1+1,c.2.append 1 u⟩
  | .curvature => c

def terminal (c : FullChart G) (l : List (SingleLetter G)) : FullChart G :=
  l.foldl next c

end FullChart

def SingleLetter.duration : SingleLetter G → ℝ
  | .interval _ u => u
  | _ => 0

def elapsed (l : List (SingleLetter G)) : ℝ := (l.map SingleLetter.duration).sum

def SingleLetter.coordinateFactor : SingleLetter G→G
  | .translate g => g
  | _ => 1

def transportInitialCoordinate (l : List (SingleLetter G)) : G :=
  ((l.map SingleLetter.coordinateFactor).prod)⁻¹

def FullChart.transportStepCoeff (coeff : ∀ n : ℕ, (Fin (n+1)→G) → (ℤ→ℝ) → ℤ→ℝ)
    (c : FullChart G) : SingleLetter G → ℝ
  | .interval _ u => transportWeight c.1
      (pulledConnectionCoeff (chartAxes c.1) c.1 (coeff (c.1+1) (Fin.snoc c.2.labels 1)))
      (update (cutCoordinates c.2.cuts) c.1 (u:ℝ))
  | _ => 1

def FullChart.transportProductCoeff (coeff : ∀ n : ℕ, (Fin (n+1)→G) → (ℤ→ℝ) → ℤ→ℝ)
    (c : FullChart G) : List (SingleLetter G) → ℝ
  | [] => 1
  | a::l => c.transportStepCoeff coeff a * (c.next a).transportProductCoeff coeff l

end Novikov.PathCalculus

namespace Novikov

def scoreChartCuts {G : Type*} {d : ℕ} (b : Fin (d+1)→G) (v : Fin d→ℝ) :
    List (ℝ×G) := List.ofFn fun i=>(v i,b i.succ)

def scoreTransportConstant (ψstar : ℝ→ℝ) (Tstar : ℝ) : ℝ :=
  1/(1+Tstar*(4*∫ t,(deriv ψstar t)^2))

end Novikov

