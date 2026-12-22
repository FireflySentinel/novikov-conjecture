module

public import Bost.KK.Descent.Factorization.CycleAlgebraBasic

@[expose] public noncomputable section

open ContinuousLinearMap TopologicalSpace CategoryTheory

namespace Bost.KK.Factorization

open Analytic Statement RealCStar Criterion.Universal

universe u v

variable {𝕜 : Type} [RCLike 𝕜] {G : Type v} [Group G] [TopologicalSpace G]
  {X Y : Obj.{u} 𝕜 G} (c : X.Cycle Y) (hc : Uniqueness.IsSA c)

local notation "M" => c.E.hilbert
local notation "D" => c.E.hilbert.adjointable
local notation "A" => cycleAlgebra c hc
local notation "B" => compact (Matrix2.E X)
local notation "P" => evenProjection c

set_option backward.isDefEq.respectTransparency false

local instance cycleCompressionCoreFactIsCStar : Fact (IsCStar 𝕜 Y.alg.carrier) := ⟨Y.admissible.2.1⟩
local instance cycleCompressionCoreNormedAlgebraReal : NormedAlgebra ℝ ↥(c.E.hilbert.adjointable) := NormedAlgebra.restrictScalars ℝ 𝕜 _
local instance cycleCompressionCoreStarModuleReal : StarModule ℝ ↥(c.E.hilbert.adjointable) where
  star_smul r T := by change star ((r : 𝕜) • T) = (r : 𝕜) • star T; rw [star_smul,RCLike.star_def,RCLike.conj_ofReal]

private theorem left_matrixEntry {R C : Type*} [Ring R] [StarRing R] [NonUnitalRing C] [StarRing C]
    (d : MatrixPair (R:=R) (C:=C)) (i j : Fin 2) (a : C) :
    d.p*d.matrixEntry i j a = d.matrixEntry i j (if i=0 then a else 0) := by
  fin_cases i <;> simp [MatrixPair.matrixEntry,MatrixPair.projection,← mul_assoc,d.p_sq,mul_sub]

private theorem right_matrixEntry {R C : Type*} [Ring R] [StarRing R] [NonUnitalRing C] [StarRing C]
    (d : MatrixPair (R:=R) (C:=C)) (i j : Fin 2) (a : C) :
    d.matrixEntry i j a*d.p = d.matrixEntry i j (if j=0 then a else 0) := by
  have h := congrArg star (left_matrixEntry d j i (star a))
  simp only [star_mul,d.matrixEntry_star,star_star,d.p_star] at h
  by_cases hj : j=0
  · simpa only [ite_eq_left hj,star_star] using h
  · simpa [hj,MatrixPair.matrixEntry] using h

include hc in
theorem q_liftMatrix_left (a : B) :
    q c (liftMatrix c (Matrix2.leftProjection X a)) = q c P * q c (liftMatrix c a) := by
  rw [quotient_liftMatrix c hc (Matrix2.leftProjection X a),quotient_liftMatrix c hc a]
  simp only [Matrix2.entry_leftProjection,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (left_matrixEntry (quotientPair c hc) i j _).symm

include hc in
theorem q_liftMatrix_right (a : B) :
    q c (liftMatrix c (Matrix2.rightProjection X a)) = q c (liftMatrix c a) * q c P := by
  rw [quotient_liftMatrix c hc (Matrix2.rightProjection X a),quotient_liftMatrix c hc a]
  simp only [Matrix2.entry_rightProjection,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (right_matrixEntry (quotientPair c hc) i j _).symm

theorem evenProjection_norm_le : ‖P‖ ≤ 1 := by
  have h : ‖P‖*‖P‖=‖P‖ := by
    rw [← CStarRing.norm_star_mul_self,evenProjection_star,evenProjection_sq]
  nlinarith [norm_nonneg P]

end Bost.KK.Factorization
