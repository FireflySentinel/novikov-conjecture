module

public import Novikov.StableStageCycles

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical Simplicial

namespace Novikov

open AdditiveAdjoint

variable {C : Type} [Category.{0} C] [Preadditive C] (d : AdditiveAdjoint C)

def StageKan (k : ℤ) : Prop :=
  ∀ (n : ℕ) (i : Fin (n+2)) (y : Fin (n+2) → stageAd d k n),
    (∀ (j j' : Fin (n+2)), j ≠ i → j' ≠ i → ∀ (S : SemiSimplexCategory) (f g : S ⟶ ⦋n⦌ₛ),
      f ≫ semiSimplexFace j = g ≫ semiSimplexFace j' →
        projectiveAdRestriction d.matrixAdjointData f (y j) =
          projectiveAdRestriction d.matrixAdjointData g (y j')) →
    ∃ x : stageAd d k (n+1), ∀ j, j ≠ i →
      projectiveAdRestriction d.matrixAdjointData (semiSimplexFace j) x = y j

end Novikov
