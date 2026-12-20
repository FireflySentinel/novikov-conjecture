module

public import Novikov.ProjectionPathClass

@[expose] public section

noncomputable section

namespace Novikov

open Bost Cut PathCalculus Sampling Filter HermitianFormData
open scoped Matrix Matrix.Norms.Operator Novikov.Cut Classical

variable {G K A : Type*} [Group G] [Fintype K] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar]
    (Q : Group.Generators G K) (b : HermitianForm (CutAlgebra α))
    (P : InitialProjection b (fun g => Q.wordLength g))

theorem exists_initialSampling :
    letI := Q.normedGroup
    letI := countable_of_generators Q
    ∃ S : ProjectionSampling α (OriginalIndex b), S.IsSampling P.p P.κ₀ := by
  let := Q.normedGroup
  let := countable_of_generators Q
  exact exists_sampling Q P.p (freeHyperbolicPairing (ι:=Fin b.size) (R:=ℂ))
    freeHyperbolicPairing_star freeHyperbolicPairing_sq (initial_scalarPairing b P)
    P.idem P.positive P.moment

include Q P in
theorem transfer_from_initial : HermitianTransfer b := by
  let := Q.normedGroup
  let := countable_of_generators Q
  obtain ⟨S,hS⟩ := exists_initialSampling Q b P
  let := S.sizes
  let := S.dec
  exact transfer_of_samples b P S.hδ (P.κ₀/12) S.ζ S.γ (S.c/2) S.N S.sample flatTime curvedTime
    hS.zeta hS.gamma (half_pos hS.rate) hS.dimension (closedBall_sampling Q)
    (projection_samplePath b P S hS (closedBall_sampling Q)) (projection_curvedExpansion b P S hS)

end Novikov
