module

public import Novikov.OperatorSwap
public import Novikov.OperatorMultiplication
public import Novikov.TimeIntegration

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open MeasureTheory Set

def reverseTimesEquiv (m : ℕ) : Times m ≃ᵐ Times m :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) Fin.revPerm).symm

theorem reverseTimes_measurePreserving (m : ℕ) : MeasurePreserving (reverseTimesEquiv m)
    (volume.restrict (orthant m)) (volume.restrict (orthant m)) := by
  rw [orthant_measure]
  exact (measurePreserving_piCongrLeft (fun _ : Fin m => (volume : Measure ℝ).restrict (Ici 0))
    Fin.revPerm).symm _

theorem integral_reverseTimes {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] {m : ℕ}
    (f : Times m → M) : (∫ u in orthant m, f (reverseTimes u)) = ∫ u in orthant m, f u :=
  (reverseTimes_measurePreserving m).integral_comp' f

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

open IntegratedWords MeasureTheory Bost

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A]

local instance instRealOperatorStar : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def actionRealEquiv (α : IsometricAction ℂ G A) (h : G) : A ≃L[ℝ] A where
  toFun a := α h a
  invFun a := α h⁻¹ a
  left_inv a := by change α h⁻¹ (α h a) = a; rw [← α.mul_apply,inv_mul_cancel,α.one_apply]
  right_inv a := by change α h (α h⁻¹ a) = a; rw [← α.mul_apply,mul_inv_cancel,α.one_apply]
  map_add' := map_add _
  map_smul' r a := α.map_smul h (r:ℂ) a
  continuous_toFun := α.continuous h
  continuous_invFun := α.continuous h⁻¹

structure CoefficientAdjoint (α : IsometricAction ℂ G A) (p : CrossedProduct α) where
  sharp : A ≃L[ℝ] A
  one : sharp 1 = 1
  mul : ∀ a b, sharp (a*b) = sharp b * sharp a
  equivariant : ∀ g a, sharp (α g a) = α g (sharp a)
  selfAdjoint : ∀ g, p g⁻¹ = α g⁻¹ (sharp (p g))

namespace CoefficientAdjoint

variable {α : IsometricAction ℂ G A} {p : CrossedProduct α} (J : CoefficientAdjoint α p)

def atGroup (h : G) : A ≃L[ℝ] A := J.sharp.trans (actionRealEquiv α h)

theorem atGroup_apply (h : G) (a : A) : J.atGroup h a = α h (J.sharp a) := rfl

include J in
theorem groupCoefficient_reverse (l : List G) :
    groupCoefficient α p (l.reverse.map Inv.inv) =
      ((groupCoefficient α p l).1⁻¹, α (groupCoefficient α p l).1⁻¹ (J.sharp (groupCoefficient α p l).2)) := by
  induction l with
  | nil =>
    simp only [groupCoefficient,List.reverse_nil,List.map_nil,List.foldl_nil,inv_one,J.one,α.one_apply]
  | cons g l ih =>
    rw [List.reverse_cons,List.map_append,groupCoefficient_append,ih,
      show g::l=[g]++l by rfl,groupCoefficient_append,groupCoefficient_single]
    have hinv (x : A) : α g⁻¹ (α g x) = x := by rw [← α.mul_apply,inv_mul_cancel,α.one_apply]
    simp only [List.map_cons,List.map_nil,groupCoefficient_single,mul_inv_rev,J.mul,J.equivariant,
      J.selfAdjoint,α.mul_apply,map_mul (α _),hinv]

theorem coefficientAt_reverse (l : List G) (h : G) :
    coefficientAt α p (l.reverse.map Inv.inv) h = J.atGroup h (coefficientAt α p l h⁻¹) := by
  classical
  unfold coefficientAt
  rw [J.groupCoefficient_reverse]
  by_cases he : (groupCoefficient α p l).1=h⁻¹
  · simp only [he,inv_inv,ite_true,atGroup_apply]
  · simp only [ite_eq_right he,ite_eq_right (mt inv_eq_iff_eq_inv.mp he),map_zero]

variable (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    {m : ℕ} (q : IntegratedWord m) (x y : ChartTestValue G) (h : G)

theorem evaluateTerm_star (u : Times m) (g : Fin (m+1)→G) :
    evaluateTerm (R.connection τ) α p (starWord q) (reverseTimes u) (reverseIncrements m G g) x y h =
      J.atGroup h (evaluateTerm (R.connection τ) α p q u g
        (y.twist x.monomial.card) (x.twist y.monomial.card) h⁻¹) := by
  change evaluatedScalar _ _ _ _ _ _ • coefficientAt _ _ _ _ =
    J.atGroup h (evaluatedScalar _ _ _ _ _ _ • coefficientAt _ _ _ _)
  rw [evaluatedScalar_starWord,reverseIncrements_list,J.coefficientAt_reverse,map_smul]

theorem evaluateIntegratedWord_star :
    evaluateIntegratedWord (R.connection τ) α p (starWord q) x y h =
      J.atGroup h (evaluateIntegratedWord (R.connection τ) α p q
        (y.twist x.monomial.card) (x.twist y.monomial.card) h⁻¹) := by
  rw [evaluateIntegratedWord_eq,evaluateIntegratedWord_eq,← integral_reverseTimes,
    ← ContinuousLinearEquiv.integral_comp_comm]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  dsimp only
  rw [wordKernel_eq,wordKernel_eq,map_smul,ContinuousLinearEquiv.map_tsum,
    ← (reverseIncrements m G).tsum_eq]
  have hrev : (starWord q).multiplier (reverseTimes u) = q.multiplier u := by
    change q.multiplier (reverseTimes (reverseTimes u)) = _
    rw [show reverseTimes (reverseTimes u) = u by funext i; simp [reverseTimes]]
  rw [hrev]
  exact congrArg (fun a => q.multiplier u • a) (tsum_congr (J.evaluateTerm_star R τ q x y h u))

theorem evaluateSeries_star (a : RawSeries) :
    evaluateSeries (R.connection τ) α p (starRaw a) x y h =
      J.atGroup h (evaluateSeries (R.connection τ) α p a
        (y.twist x.monomial.card) (x.twist y.monomial.card) h⁻¹) := by
  unfold evaluateSeries starRaw
  rw [ContinuousLinearEquiv.map_tsum]
  apply tsum_congr
  intro k
  simp only [List.map_map,Function.comp_def,J.evaluateIntegratedWord_star]
  induction a k with
  | nil => simp
  | cons q l ih => simp only [List.map_cons,List.sum_cons,ih,map_add]

include J in
theorem starCongruence [CompleteSpace A] : TestStarCongruence R τ α p := by
  intro a b he x y h
  rw [J.evaluateSeries_star,J.evaluateSeries_star,he]

end CoefficientAdjoint

end Novikov.PathCalculus
