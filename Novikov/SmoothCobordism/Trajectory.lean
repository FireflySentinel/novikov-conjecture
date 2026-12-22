module

public import Novikov.SmoothCobordism.Morse

@[expose] public section

noncomputable section

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

def criticalOfIndex (ξ : f.GradientLikeField) (l : ℕ) : Set c.total :=
  {p | ∃ hp : p ∈ f.criticalPoints, ξ.index p hp = l}

def trajectory (ξ : f.GradientLikeField) (p q : c.total) : Set c.total :=
  insert p (insert q (ξ.rightHandSet p ∩ ξ.leftHandSet q))

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
