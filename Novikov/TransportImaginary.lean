module

public import Novikov.StableRationalHurewicz
public import Novikov.OrbitProjectiveSpectrum

@[expose] public section

noncomputable section

open CategoryTheory

namespace Novikov

open AdditiveAdjoint

variable {G A S : Type} [Group G] [MulAction G S] [CStarAlgebra A]
    (α : Bost.IsometricAction ℂ G A) [α.PreservesStar]

def transportProjectiveImaginary :
    (transportAdjointData (S:=S) α).matrixAdjointData.ProjectiveImaginary := by
  apply projectiveImaginaryOfLinear
  intro P Q f
  apply Mat_.hom_ext
  intro i j
  apply Subtype.ext
  change star (Complex.I • (f j i).val) = -(Complex.I • star (f j i).val)
  rw [star_smul, Complex.star_def, Complex.conj_I, neg_smul]

end Novikov
