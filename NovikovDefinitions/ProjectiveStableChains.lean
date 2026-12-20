module

public import NovikovDefinitions.ProjectiveCobordism
public import NovikovDefinitions.StableSemiSimplicialChains

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents Opposite
open scoped Classical Simplicial

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)
    [HasFiniteBiproducts C] [HasZeroObject (Karoubi C)]

variable (z : ProjectiveChain (C:=C)) (hz : IsZero z)

def projectiveStableSemiSimplicialDataAt : RationalStableSemiSimplicialData.{max u v} where
  level := projectiveCobordismLevel d
  isBase k n A := A.val = zeroProjectiveAdDataAt d z k ⦋n⦌ₛ
  isSuspension _ _ A B := B.val = coneAdDataAt d z hz A.val

def projectiveStableRationalChainsAt : ChainComplex (ModuleCat.{max u v} ℚ) ℤ :=
  (projectiveStableSemiSimplicialDataAt d z hz).stableChains

end Novikov.AdditiveAdjoint
