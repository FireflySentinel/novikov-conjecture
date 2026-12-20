module

public import Novikov.BottBaseClass
public import Novikov.BottPhasePair

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval
open Matrix

namespace Novikov.BottIndex

variable {R ι κ μ : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R]
    [CompleteSpace R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]
    [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

set_option backward.isDefEq.respectTransparency false

local notation "D" => Matrix (PaddedLineIndex ι κ μ) (PaddedLineIndex ι κ μ) R

local instance paddedNormTopology : TopologicalSpace D :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing D)))))

local instance paddedContinuousStar : ContinuousStar D :=
  inferInstanceAs (@ContinuousStar D instTopologicalSpaceMatrix inferInstance)

theorem paddedLine_clutch_path_vanish (p J : Matrix ι ι R) (K : Matrix κ κ R) (L : Matrix μ μ R)
    (S : D) (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p)
    (hK : Kᴴ=K) (hKK : K*K=1) (hL : Lᴴ=L) (hLL : L*L=1)
    (hS : S*S=1) (hSJ : Sᴴ*paddedLinePairing J K L=paddedLinePairing J K L*S)
    (hP : paddedLineBase p S*paddedLineBase p S=paddedLineBase p S)
    (hPJ : (paddedLineBase p S)ᴴ*paddedLinePairing J K L=paddedLinePairing J K L*paddedLineBase p S)
    (x y z : RelativePair (ContinuousMap.const LoopCircle (paddedLinePairing J K L)))
    (hx : ∀ t : I, x.v ((t:ℝ):LoopCircle)=1-paddedLineBase p S+Cut.loop (squareX t) • paddedLineBase p S)
    (huy : Commute x.u y.u) (hvy : Commute x.v y.v)
    (F G : C(LoopCircle,D))
    (hF : F*F=1) (hFJ : star F*ContinuousMap.const LoopCircle (paddedLinePairing J K L)*F=
        -ContinuousMap.const LoopCircle (paddedLinePairing J K L))
    (hyu : Commute F y.u) (hyv : Commute F y.v)
    (hG : G*G=1) (hGJ : star G*ContinuousMap.const LoopCircle (paddedLinePairing J K L)*G=
        -ContinuousMap.const LoopCircle (paddedLinePairing J K L))
    (hzu : Commute G z.u) (hzv : Commute G z.v)
    (h : Path (RelativePair.mul x y) z) :
    (1:ℚ) ⊗ₜ[ℤ] Witt.ofData (HermitianFormData.projectionForm p J hp hJ hJJ hpJ)=0 := by
  let H := RelativePair.double_null_of_hyperbolic_stable_path x y z huy hvy F hF hFJ hyu hyv
    G hG hGJ hzu hzv h
  have hzero := doubled_clipped_phase_witt_zero (paddedLineBase p S) (paddedLinePairing J K L)
    hP (paddedLinePairing_star J K L hJ hK hL) (paddedLinePairing_sq J K L hJJ hKK hLL) hPJ x hx H
  exact rational_paddedLineBase_zero p J K L S hp hJ hJJ hpJ hK hKK hL hLL hS hSJ hP hPJ hzero

end Novikov.BottIndex
