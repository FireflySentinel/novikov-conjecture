module

public import Bost.KK.Descent.Factorization.CycleAlgebraBasicGraph

@[expose] public noncomputable section

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "B" => compact (Matrix2.E X)

set_option backward.isDefEq.respectTransparency true

attribute [local instance] cycleAlgebraBasicCoefficientCStar cycleAlgebraBasicRealAlgebra
  cycleAlgebraBasicRealStarModule

def cycleAlgebra : NonUnitalStarSubalgebra 𝕜 (cycleAmbient c) :=
  starGraph (liftQuotientHom c hc) ((q c).toRingHom.toNonUnitalRingHom)
    (q_liftMatrix_star c hc) (map_star (q c)) (quotient_graph_smul c)

theorem cycleAlgebra_mem (a : cycleAmbient c) : a ∈ cycleAlgebra c hc ↔
    (a.2-liftMatrix c a.1).val ∈ (M).compactOperators := by
  exact quotient_graph_iff c a

theorem cycleAlgebra_closed : IsClosed (cycleAlgebra c hc : Set (cycleAmbient c)) := by
  have hq : Continuous (q c) := (cycleCompactIdeal c).quotientStarHom_continuous
  exact isClosed_eq (hq.comp continuous_snd) (hq.comp ((liftMatrix c).continuous.comp continuous_fst))

instance : CompleteSpace (cycleAlgebra c hc) := by
  let : CompleteSpace ↥B := (Matrix2.obj X).alg.complete
  let : CompleteSpace ↥(c.E.hilbert.adjointable) := (M).isClosed_adjointable.completeSpace_coe
  let : CompleteSpace (cycleAmbient c) := inferInstanceAs (CompleteSpace (↥B × ↥(c.E.hilbert.adjointable)))
  exact (cycleAlgebra_closed c hc).completeSpace_coe

end Bost.KK.Factorization
