module

public import Novikov.LFormationCircleFormDescent
public import Novikov.LFormationClutchPush

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix unitInterval

namespace Novikov

open BottIndex BottPeriodicity HermitianFormData

variable {R : Type} [NormedRing R] [StarRing R] [ContinuousStar R]
  {ι : Type} [Fintype ι]

variable (a : HermitianFormData C(I,R) ι)
  (h : a.map (torusEvaluation (0:I))=a.map (torusEvaluation (1:I)))

set_option backward.isDefEq.respectTransparency false in
def descendCircleForm : HermitianFormData C(LoopCircle,R) ι where
  projection := descendCircleMatrix a.projection (congrArg HermitianFormData.projection h)
  gram := descendCircleMatrix a.gram (congrArg HermitianFormData.gram h)
  inverse := descendCircleMatrix a.inverse (congrArg HermitianFormData.inverse h)
  projection_sq := by
    apply circlePullbackMatrix_injective
    simp only [Matrix.map_mul]
    rw [descendCircleMatrix_pullback a.projection (congrArg HermitianFormData.projection h)]
    exact a.projection_sq
  gram_corner := by
    apply circlePullbackMatrix_injective
    simp only [Matrix.map_mul,map_conjTranspose]
    rw [descendCircleMatrix_pullback a.projection (congrArg HermitianFormData.projection h)]
    rw [descendCircleMatrix_pullback a.gram (congrArg HermitianFormData.gram h)]
    exact a.gram_corner
  gram_selfAdjoint := by
    apply circlePullbackMatrix_injective
    simp only [map_conjTranspose]
    rw [descendCircleMatrix_pullback a.gram (congrArg HermitianFormData.gram h)]
    exact a.gram_selfAdjoint
  inverse_corner := by
    apply circlePullbackMatrix_injective
    simp only [Matrix.map_mul,map_conjTranspose]
    rw [descendCircleMatrix_pullback a.projection (congrArg HermitianFormData.projection h)]
    rw [descendCircleMatrix_pullback a.inverse (congrArg HermitianFormData.inverse h)]
    exact a.inverse_corner
  inverse_gram := by
    apply circlePullbackMatrix_injective
    simp only [Matrix.map_mul]
    rw [descendCircleMatrix_pullback a.inverse (congrArg HermitianFormData.inverse h)]
    rw [descendCircleMatrix_pullback a.gram (congrArg HermitianFormData.gram h)]
    rw [descendCircleMatrix_pullback a.projection (congrArg HermitianFormData.projection h)]
    exact a.inverse_gram
  gram_inverse := by
    apply circlePullbackMatrix_injective
    simp only [Matrix.map_mul,map_conjTranspose]
    rw [descendCircleMatrix_pullback a.gram (congrArg HermitianFormData.gram h)]
    rw [descendCircleMatrix_pullback a.inverse (congrArg HermitianFormData.inverse h)]
    rw [descendCircleMatrix_pullback a.projection (congrArg HermitianFormData.projection h)]
    exact a.gram_inverse

theorem descendCircleForm_pullback : circlePulledForm (descendCircleForm a h)=a := by
  apply HermitianFormData.ext'
  · exact descendCircleMatrix_pullback a.projection (congrArg HermitianFormData.projection h)
  · exact descendCircleMatrix_pullback a.gram (congrArg HermitianFormData.gram h)
  · exact descendCircleMatrix_pullback a.inverse (congrArg HermitianFormData.inverse h)

theorem descendCircleForm_base : circleBaseForm (descendCircleForm a h)=a.map (torusEvaluation (0:I)) := by
  have he := congrArg (fun b : HermitianFormData C(I,R) ι=>b.map (torusEvaluation (0:I)))
    (descendCircleForm_pullback a h)
  exact (circlePulled_eval_zero (descendCircleForm a h)).symm.trans he

end Novikov
