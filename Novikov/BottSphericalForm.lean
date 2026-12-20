module

public import Novikov.BottStableIndexComparison
public import Novikov.BottExteriorClutch

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval
open Matrix Bost

namespace Novikov.BottIndex

open BottPeriodicity HermitianFormData

set_option backward.isDefEq.respectTransparency false

abbrev Sphere := Cut.Sphere

variable {R : Type*} {d e : Type} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]
    [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

local instance sphericalCoefficientStar : ContinuousStar C(Sphere,R) :=
  ⟨by apply ContinuousMap.continuous_of_continuous_uncurry; exact continuous_star.comp continuous_eval⟩

local instance sphericalMatrixNormTopology (k : Type*) [Fintype k] [DecidableEq k] : TopologicalSpace (Matrix k k R) :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _
      (Matrix.linftyOpNormedRing : NormedRing (Matrix k k R))))))

local instance sphericalMatrixContinuousStar (k : Type*) [Fintype k] [DecidableEq k] : ContinuousStar (Matrix k k R) :=
  inferInstanceAs (@ContinuousStar (Matrix k k R) instTopologicalSpaceMatrix inferInstance)

structure SphericalForm (R : Type*) (d : Type) [NormedRing R] [StarRing R] [ContinuousStar R] [Fintype d] [DecidableEq d] where
  projection : Matrix d d C(Sphere,R)
  pairing : Matrix d d R
  idem : projection*projection=projection
  selfAdjoint : pairingᴴ=pairing
  involution : pairing*pairing=1
  orthogonal : projectionᴴ*pairing.map (constantStar Sphere R)=pairing.map (constantStar Sphere R)*projection
  transport : CylinderTransport (projection.map (evaluationStar Sphere R OnePoint.infty))
    pairing (sphereCylinder (evaluateMatrixFamily projection))

namespace SphericalForm

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem constantPairing_star (a : SphericalForm R d) :
    (a.pairing.map (constantStar Sphere R))ᴴ=a.pairing.map (constantStar Sphere R) := by
  rw [← map_conjTranspose,a.selfAdjoint]

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem constantPairing_sq (a : SphericalForm R d) :
    a.pairing.map (constantStar Sphere R)*a.pairing.map (constantStar Sphere R)=1 := by
  rw [← Matrix.map_mul,a.involution,Matrix.map_one _ (map_zero _) (by rfl)]

def data (a : SphericalForm R d) : HermitianFormData C(Sphere,R) d :=
  projectionForm a.projection (a.pairing.map (constantStar Sphere R)) a.idem
    a.constantPairing_star a.constantPairing_sq a.orthogonal

def base (a : SphericalForm R d) : Matrix d d R :=
  a.projection.map (evaluationStar Sphere R OnePoint.infty)

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem base_sq (a : SphericalForm R d) : a.base*a.base=a.base := by
  unfold base
  rw [← Matrix.map_mul,a.idem]

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem base_orthogonal (a : SphericalForm R d) : a.baseᴴ*a.pairing=a.pairing*a.base := by
  have h := congrArg (fun M : Matrix d d C(Sphere,R) => M.map (evaluationStar Sphere R OnePoint.infty)) a.orthogonal
  change (a.projection.map (evaluationStar Sphere R OnePoint.infty))ᴴ*a.pairing=
    a.pairing*(a.projection.map (evaluationStar Sphere R OnePoint.infty))
  rw [Matrix.map_mul,Matrix.map_mul,map_conjTranspose] at h
  have he : (a.pairing.map (constantStar Sphere R)).map (evaluationStar Sphere R OnePoint.infty)=a.pairing := rfl
  rwa [he] at h

def clutch (a : SphericalForm R d) : RelativePair (ContinuousMap.const LoopCircle a.pairing) :=
  a.transport.clutch a.base_sq a.base_orthogonal a.selfAdjoint a.involution
    (sphereCylinder_top (evaluateMatrixFamily a.projection))

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem clutch_u (a : SphericalForm R d) (t : LoopCircle) :
    a.clutch.u t=projectedUnitary (a.transport.U (1,t)) a.base := rfl

def ofData (a : HermitianFormData C(Sphere,R) d) (J : Matrix d d R)
    (hJ : Jᴴ=J) (hJJ : J*J=1)
    (h : a.gram=J.map (constantStar Sphere R)*a.projection)
    (H : CylinderTransport (a.projection.map (evaluationStar Sphere R OnePoint.infty))
      J (sphereCylinder (evaluateMatrixFamily a.projection))) : SphericalForm R d where
  projection := a.projection
  pairing := J
  idem := a.projection_sq
  selfAdjoint := hJ
  involution := hJJ
  orthogonal := by
    calc
      _ = (J.map (constantStar Sphere R)*a.projection)ᴴ := by rw [Matrix.conjTranspose_mul,← map_conjTranspose,hJ]
      _ = _ := by rw [← h,a.gram_selfAdjoint,h]
  transport := H

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem ofData_data (a : HermitianFormData C(Sphere,R) d) (J : Matrix d d R)
    (hJ : Jᴴ=J) (hJJ : J*J=1)
    (h : a.gram=J.map (constantStar Sphere R)*a.projection)
    (H : CylinderTransport (a.projection.map (evaluationStar Sphere R OnePoint.infty))
      J (sphereCylinder (evaluateMatrixFamily a.projection))) :
    (ofData a J hJ hJJ h H).data=a :=
  (LTheory.data_eq_of_proj_gram (a:=a) (b:=(ofData a J hJ hJJ h H).data) rfl h).symm

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R]
    [DecidableEq d] [DecidableEq e] in
theorem cylinder_block (p : Matrix d d C(Sphere,R)) (q : Matrix e e C(Sphere,R)) :
    sphereCylinder (evaluateMatrixFamily (blockPair p q))=
      blockFamily (sphereCylinder (evaluateMatrixFamily p)) (sphereCylinder (evaluateMatrixFamily q)) := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  obtain ⟨z,rfl⟩ := loopCircle_surjective t
  rw [sphereCylinder_apply]
  change (blockPair p q).map _=fromBlocks (sphereCylinder (evaluateMatrixFamily p) (s,(z:ℝ))) 0 0
    (sphereCylinder (evaluateMatrixFamily q) (s,(z:ℝ)))
  rw [sphereCylinder_apply,sphereCylinder_apply,map_blockPair]
  rfl

def sum (a : SphericalForm R d) (b : SphericalForm R e) : SphericalForm R (d⊕e) where
  projection := blockPair a.projection b.projection
  pairing := blockPair a.pairing b.pairing
  idem := by simp [blockPair,fromBlocks_multiply,a.idem,b.idem]
  selfAdjoint := blockPair_selfAdjoint _ _ a.selfAdjoint b.selfAdjoint
  involution := blockPair_square _ _ a.involution b.involution
  orthogonal := by
    rw [map_blockPair]
    simp [blockPair,fromBlocks_multiply,fromBlocks_conjTranspose,a.orthogonal,b.orthogonal]
  transport :=
    { U := blockFamily a.transport.U b.transport.U
      V := blockFamily a.transport.V b.transport.V
      inverse := (a.transport.block b.transport).inverse
      transports := by
        intro t
        rw [cylinder_block,map_blockPair]
        exact (a.transport.block b.transport).transports t
      unitary := (a.transport.block b.transport).unitary
      bottom := (a.transport.block b.transport).bottom }

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem sum_data (a : SphericalForm R d) (b : SphericalForm R e) :
    (a.sum b).data=a.data.orthogonalSum b.data := by
  unfold data
  have he : (a.sum b).pairing.map (constantStar Sphere R)=
      blockPair (a.pairing.map (constantStar Sphere R)) (b.pairing.map (constantStar Sphere R)) :=
    map_blockPair _ _ _
  apply HermitianFormData.ext'
  · rfl
  · change (a.sum b).pairing.map (constantStar Sphere R)*blockPair a.projection b.projection=_
    rw [he]
    simp [blockPair,projectionForm,orthogonalSum,fromBlocks_multiply]
  · change blockPair a.projection b.projection*(a.sum b).pairing.map (constantStar Sphere R)=_
    rw [he]
    simp [blockPair,projectionForm,orthogonalSum,fromBlocks_multiply]

omit [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem sum_clutch (a : SphericalForm R d) (b : SphericalForm R e) :
    (a.sum b).clutch=blockRelativePair a.clutch b.clutch := by
  apply RelativePair.ext_u
  apply ContinuousMap.ext
  intro t
  rw [clutch_u]
  change projectedUnitary (blockPair (a.transport.U (1,t)) (b.transport.U (1,t)))
    ((blockPair a.projection b.projection).map (evaluationStar Sphere R OnePoint.infty)) = _
  rw [map_blockPair]
  change projectedUnitary (fromBlocks (a.transport.U (1,t)) 0 0 (b.transport.U (1,t)))
    (fromBlocks a.base 0 0 b.base) = _
  rw [projectedUnitary_block]
  rfl

theorem stableClutchData_of_class (a : SphericalForm R d) (b : SphericalForm R e)
    (h : Witt.ofData a.data=Witt.ofData b.data) : StableClutchData a.pairing b.pairing a.clutch b.clutch :=
  stableEq_clutch_path _ _ _ _ a.idem a.constantPairing_star a.constantPairing_sq a.orthogonal
    b.idem b.constantPairing_star b.constantPairing_sq b.orthogonal (stableEq_of_ofData_eq _ _ h)
    a.transport b.transport a.clutch b.clutch a.clutch_u b.clutch_u

end SphericalForm

end Novikov.BottIndex
