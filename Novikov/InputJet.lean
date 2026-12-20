module

public import Novikov.TraceSharp
public import Novikov.Curvature.NormalizedDerivatives

@[expose] public section

noncomputable section

namespace Novikov.CurvatureParameters

open PathCalculus
open scoped ContDiff

variable {G : Type*} [Group G] [PseudoMetricSpace G] [DecidableEq G]

theorem inputConnectionJetBound (p : CurvatureParameters G) (s : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ k ≤ s, p.directionalJetBound k B) (τ : Set.Icc (0:ℝ) 1) (i : RowIndex G) :
    InputConnectionJetBound (p.connection τ) i s (2*B) := by
  let : MeasurableSpace G := ⊤
  let : MeasurableSingletonClass G := ⟨fun _ => trivial⟩
  intro r hr _ I _
  have hv : validCutCoordinates i.full.2.cuts := ⟨i.strict.1.monotone,fun j => (i.strict.2 j).le⟩
  rw [localDerivs_coeff]
  exact (p.connectionDerivativeBound_ofPair r.length B hB (hb _ hr) τ _ _ _ hv I r rfl).1

end Novikov.CurvatureParameters
