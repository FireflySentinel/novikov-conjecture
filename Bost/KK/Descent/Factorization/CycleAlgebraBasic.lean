module

public import Bost.KK.Descent.Factorization.CycleAlgebraBasicClosed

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

instance : CStarRing (cycleAlgebra c hc) where
  norm_mul_self_le a := by
    let : CStarRing ↥B := (Matrix2.obj X).alg.cstarRing
    let : CStarRing ↥(c.E.hilbert.adjointable) :=
      ⟨fun T => by
        change ‖T.val‖*‖T.val‖ ≤ ‖(star T).val*T.val‖
        simpa only [pow_two] using ((M).isAdjoint_star T).norm_mul_self_le⟩
    let : CStarRing (cycleAmbient c) := inferInstanceAs (CStarRing (↥B × ↥(c.E.hilbert.adjointable)))
    exact CStarRing.norm_mul_self_le (a.val : cycleAmbient c)

instance cycleAlgebra_normedSpaceReal : NormedSpace ℝ (cycleAlgebra c hc) :=
  NormedSpace.restrictScalars ℝ 𝕜 _

instance : IsScalarTower ℝ 𝕜 (cycleAlgebra c hc) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

instance : IsScalarTower ℝ (cycleAlgebra c hc) (cycleAlgebra c hc) :=
  ⟨fun r x y => smul_mul_assoc (algebraMap ℝ 𝕜 r) x y⟩

instance : SMulCommClass ℝ (cycleAlgebra c hc) (cycleAlgebra c hc) :=
  ⟨fun r x y => smul_comm (algebraMap ℝ 𝕜 r) x y⟩

end Bost.KK.Factorization
